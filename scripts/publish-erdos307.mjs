#!/usr/bin/env node
/**
 * Publish a verified, append-only Erdős #307 research snapshot.
 *
 * Usage:
 *   node scripts/publish-erdos307.mjs --repo ~/tmp/simp.AI-erdos307
 *   node scripts/publish-erdos307.mjs --repo ... --push --pr
 *   node scripts/publish-erdos307.mjs --repo ... --verify --jobs 4
 *
 * Safety:
 * - requires a clean clone whose main equals origin/main
 * - verifies the origin is the expected public repository
 * - creates a new snapshot-* branch; never commits directly on main
 * - never force-pushes, merges, or rewrites published tags
 * - refreshes snapshots, proof sources, manifest, counts and README markers
 * - optionally runs the full Lean verification before committing
 */
import { createHash } from "node:crypto";
import { execFileSync } from "node:child_process";
import {
  existsSync, mkdirSync, readFileSync, readdirSync, rmSync, statSync, writeFileSync,
} from "node:fs";
import { homedir } from "node:os";
import { basename, dirname, join, relative, resolve } from "node:path";

const EXPECTED_REPO = "test1-deepthought/simp.AI-erdos307";
const EXPECTED_URL = `https://github.com/${EXPECTED_REPO}.git`;
const home = homedir();
const args = process.argv.slice(2);

function usage() {
  console.log(`Usage: node scripts/publish-erdos307.mjs [options]

Options:
  --repo <path>          Public repository working clone (default: ~/tmp/simp.AI-erdos307)
  --artifacts <path>     Root containing erdos-307-* run directories (default: ~/tmp)
  --seeds <path>         Curated seed directory (default: ~/simp-seeds)
  --snapshot-id <id>     Snapshot identifier (default: UTC timestamp)
  --branch <name>        New branch name (default: snapshot-<snapshot-id>)
  --verify               Run the full Lean verifier before committing
  --jobs <n>             Lean verification jobs when --verify is used (default: 4)
  --push                 Push the new branch to origin (no force)
  --pr                   Push and open a pull request against main (implies --push)
  --allow-any-remote     Skip the expected-origin safety check (for testing only)
  --help                 Show this help
`);
}
function optionValue(name, fallback) {
  const i = args.indexOf(name);
  if (i < 0) return fallback;
  if (i + 1 >= args.length || args[i + 1].startsWith("--")) throw new Error(`${name} requires a value`);
  return args[i + 1];
}
if (args.includes("--help")) { usage(); process.exit(0); }
const options = {
  repo: resolve(optionValue("--repo", join(home, "tmp", "simp.AI-erdos307"))),
  artifacts: resolve(optionValue("--artifacts", join(home, "tmp"))),
  seeds: resolve(optionValue("--seeds", join(home, "simp-seeds"))),
  snapshotId: optionValue("--snapshot-id", new Date().toISOString().replace(/[-:]/g, "").replace(/\.\d+Z$/, "Z")),
  branch: optionValue("--branch", ""),
  verify: args.includes("--verify"),
  jobs: Number(optionValue("--jobs", "4")),
  push: args.includes("--push") || args.includes("--pr"),
  pr: args.includes("--pr"),
  allowAnyRemote: args.includes("--allow-any-remote"),
};
if (!Number.isSafeInteger(options.jobs) || options.jobs < 1) throw new Error("--jobs must be a positive integer");
if (!/^[A-Za-z0-9._-]+$/.test(options.snapshotId)) throw new Error("Snapshot id contains unsupported characters");
const branchName = options.branch || `snapshot-${options.snapshotId}`;
if (!/^[A-Za-z0-9._/-]+$/.test(branchName) || branchName === "main") throw new Error("Invalid branch name");

function git(cwd, gitArgs, { allowFailure = false } = {}) {
  try {
    return execFileSync("git", gitArgs, { cwd, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] }).trimEnd();
  } catch (error) {
    if (allowFailure) return null;
    const detail = String(error?.stderr ?? error?.stdout ?? error?.message ?? error).trim();
    throw new Error(`git ${gitArgs.join(" ")} failed${detail ? `: ${detail}` : ""}`);
  }
}
function sha256(value) { return createHash("sha256").update(value).digest("hex"); }
function sanitize(value) {
  if (Array.isArray(value)) return value.map(sanitize);
  if (value && typeof value === "object") {
    return Object.fromEntries(Object.entries(value).map(([k, v]) => [k, sanitize(v)]));
  }
  if (typeof value === "string") {
    return value
      .replaceAll(join(home, "lean4-sandbox"), "<workspace>/lean4-sandbox")
      .replaceAll(home, "<home>");
  }
  return value;
}
function writeJson(path, value) {
  mkdirSync(dirname(path), { recursive: true });
  writeFileSync(path, `${JSON.stringify(sanitize(value), null, 2)}\n`, "utf8");
}
function walkFiles(root) {
  const out = [];
  if (!existsSync(root)) return out;
  for (const entry of readdirSync(root, { withFileTypes: true })) {
    const path = join(root, entry.name);
    if (entry.isDirectory()) out.push(...walkFiles(path));
    else if (entry.isFile()) out.push(path);
  }
  return out;
}
function findPlan(runRoot) {
  const plans = walkFiles(join(runRoot, "proof")).filter((p) => basename(p) === "plan.json");
  return plans[0] ? { planPath: plans[0], frontierPath: join(dirname(plans[0]), "frontier.json"), dir: dirname(plans[0]) } : undefined;
}
function statusCounts(goals) {
  const counts = {};
  for (const goal of goals) counts[goal.status] = (counts[goal.status] ?? 0) + 1;
  return counts;
}
function csvCell(value) {
  if (Array.isArray(value)) value = value.join(",");
  const text = value === undefined || value === null ? "" : String(value);
  return /[",\n\r]/.test(text) ? `"${text.replaceAll('"', '""')}"` : text;
}
function writeCsv(path, rows, columns) {
  mkdirSync(dirname(path), { recursive: true });
  const lines = [columns.join(",")];
  for (const row of rows) lines.push(columns.map((column) => csvCell(row[column])).join(","));
  writeFileSync(path, `${lines.join("\n")}\n`, "utf8");
}
function localTimestamp(date = new Date()) {
  return new Intl.DateTimeFormat("en-AU", {
    timeZone: "Australia/Sydney", year: "numeric", month: "long", day: "numeric",
    hour: "2-digit", minute: "2-digit", hour12: false, timeZoneName: "short",
  }).format(date).replace(",", " at");
}
function replaceBlock(readme, start, end, body) {
  const pattern = new RegExp(`${start}[\\s\\S]*?${end}`, "u");
  if (!pattern.test(readme)) throw new Error(`README is missing markers ${start} .. ${end}`);
  return readme.replace(pattern, `${start}\n${body.trim()}\n${end}`);
}

// 1. Locate/validate public repository.
if (!existsSync(options.repo)) {
  console.log(`Cloning ${EXPECTED_URL} into ${options.repo}...`);
  mkdirSync(dirname(options.repo), { recursive: true });
  execFileSync("git", ["clone", EXPECTED_URL, options.repo], { stdio: "inherit" });
}
const repo = options.repo;
if (!existsSync(join(repo, ".git"))) throw new Error(`Not a git working clone: ${repo}`);
const originUrl = git(repo, ["remote", "get-url", "origin"]);
if (!options.allowAnyRemote && !originUrl.replace(/^git@github\.com:/, "https://github.com/").includes(EXPECTED_REPO)) {
  throw new Error(`Refusing to update unexpected origin: ${originUrl}`);
}
if (git(repo, ["status", "--porcelain"])) throw new Error("Working tree is not clean; commit, stash or discard changes first");
if (git(repo, ["branch", "--show-current"]) !== "main") throw new Error("Repository must be on local main before publishing a snapshot");
git(repo, ["fetch", "origin"]);
const head = git(repo, ["rev-parse", "HEAD"]);
const remoteHead = git(repo, ["rev-parse", "origin/main"]);
if (head !== remoteHead) throw new Error("Local main does not exactly match origin/main; update the clone first");
if (git(repo, ["branch", "--list", branchName])) throw new Error(`Branch already exists: ${branchName}`);

// 2. Load local archives and compute snapshot.
const runRoots = existsSync(options.artifacts)
  ? readdirSync(options.artifacts, { withFileTypes: true })
    .filter((entry) => entry.isDirectory() && entry.name.startsWith("erdos-307-"))
    .map((entry) => join(options.artifacts, entry.name))
    .filter((dir) => findPlan(dir))
  : [];
if (!runRoots.length) throw new Error(`No Erdős #307 run archives found under ${options.artifacts}`);
const runInfo = runRoots.map((dir) => {
  const found = findPlan(dir);
  const plan = JSON.parse(readFileSync(found.planPath, "utf8"));
  const mtimeMs = statSync(found.planPath).mtimeMs;
  return { id: basename(dir), dir, ...found, plan, mtimeMs };
}).sort((a, b) => (a.plan.createdAt ?? "").localeCompare(b.plan.createdAt ?? "") || a.id.localeCompare(b.id));
const currentRun = [...runInfo].sort((a, b) => b.mtimeMs - a.mtimeMs)[0];
const currentPlan = currentRun.plan;
const currentStats = statusCounts(currentPlan.goals ?? []);
const currentVerifiedGoals = (currentPlan.goals ?? []).filter((g) => g.status === "verified");

const seedRootDirs = existsSync(options.seeds)
  ? readdirSync(options.seeds, { withFileTypes: true })
    .filter((entry) => entry.isDirectory() && /^erdos-307-.*-curated-(\d+)$/u.test(entry.name))
    .map((entry) => {
      const number = Number(entry.name.match(/-curated-(\d+)$/u)[1]);
      const path = join(options.seeds, entry.name);
      const planPath = join(path, "plan.json");
      return existsSync(planPath) ? { id: `curated-${number}`, number, path, planPath, plan: JSON.parse(readFileSync(planPath, "utf8")), mtimeMs: statSync(planPath).mtimeMs } : undefined;
    })
    .filter(Boolean)
    .sort((a, b) => a.number - b.number)
  : [];

const existingLineagePath = join(repo, "data", "lineage.json");
const existingLineage = existsSync(existingLineagePath) ? JSON.parse(readFileSync(existingLineagePath, "utf8")) : undefined;
const seedSource = new Map((existingLineage?.seeds ?? []).filter((s) => s.source_run).map((s) => [s.id, s.source_run]));
const runLoadedSeed = new Map((existingLineage?.runs ?? []).filter((r) => r.loaded_seed).map((r) => [r.id, r.loaded_seed]));

for (const seed of seedRootDirs) {
  if (seedSource.has(seed.id)) continue;
  const seedGoals = new Set((seed.plan.goals ?? []).map((g) => g.name));
  const seedVerified = (seed.plan.goals ?? []).filter((g) => g.status === "verified").length;
  const candidates = runInfo
    .filter((run) => run.mtimeMs <= seed.mtimeMs && (run.plan.goals ?? []).length)
    .map((run) => {
      const names = new Set((run.plan.goals ?? []).map((g) => g.name));
      const overlap = [...seedGoals].filter((name) => names.has(name)).length;
      return { run, overlap, contains: overlap === seedGoals.size, verified: (run.plan.goals ?? []).filter((g) => g.status === "verified").length };
    })
    .filter((candidate) => candidate.contains)
    .sort((a, b) => Math.abs(a.verified - seedVerified) - Math.abs(b.verified - seedVerified) || b.overlap - a.overlap || b.run.mtimeMs - a.run.mtimeMs);
  if (candidates[0]) seedSource.set(seed.id, candidates[0].run.id);
  else console.warn(`Warning: could not infer source run for ${seed.id}`);
}
for (const run of runInfo) {
  if (runLoadedSeed.has(run.id)) continue;
  const created = Date.parse(run.plan.createdAt ?? "");
  const candidates = seedRootDirs.filter((seed) => Number.isFinite(created) && seed.mtimeMs <= created).sort((a, b) => b.mtimeMs - a.mtimeMs);
  runLoadedSeed.set(run.id, candidates[0]?.id ?? null);
}

// 3. Create branch before writing so a failure leaves main untouched.
git(repo, ["checkout", "-b", branchName]);
let committed = false;
try {
  // 4. Refresh sanitized run and seed snapshots.
  const runRecords = [];
  for (const run of runInfo) {
    const plan = sanitize(run.plan);
    const outDir = join(repo, "snapshots", "runs", run.id);
    writeJson(join(outDir, "plan.json"), plan);
    if (existsSync(run.frontierPath)) writeJson(join(outDir, "frontier.json"), JSON.parse(readFileSync(run.frontierPath, "utf8")));
    const counts = statusCounts(plan.goals ?? []);
    const refuted = (plan.goals ?? []).filter((g) => g.refutedBy && g.status !== "verified").length;
    runRecords.push({
      id: run.id, created_at: plan.createdAt, updated_at: plan.updatedAt,
      archive_mtime_local: new Intl.DateTimeFormat("sv-SE", { timeZone: "Australia/Sydney", year: "numeric", month: "2-digit", day: "2-digit", hour: "2-digit", minute: "2-digit", second: "2-digit" }).format(new Date(run.mtimeMs)).replace(" ", "T") + "+11:00",
      loaded_seed: runLoadedSeed.get(run.id) ?? null,
      goals: (plan.goals ?? []).length, verified: counts.verified ?? 0, pending: counts.pending ?? 0,
      refuted_by_evidence: refuted, relations: (plan.relations ?? []).length,
      module_declarations: (plan.moduleDeclarations ?? []).length,
      strategies: (plan.strategicProgress?.strategies ?? []).length,
      target_approved: plan.targetApproved, target_verified: plan.targetVerified, target_refuted: plan.targetRefuted,
      snapshot: `snapshots/runs/${run.id}/plan.json`,
    });
  }
  const seedRecords = [];
  for (const seed of seedRootDirs) {
    const plan = sanitize(seed.plan);
    writeJson(join(repo, "snapshots", "seeds", seed.id, "plan.json"), plan);
    const counts = statusCounts(plan.goals ?? []);
    seedRecords.push({
      id: seed.id, directory_name: basename(seed.path), source_run: seedSource.get(seed.id) ?? null,
      sealed_at_local: new Intl.DateTimeFormat("sv-SE", { timeZone: "Australia/Sydney", year: "numeric", month: "2-digit", day: "2-digit", hour: "2-digit", minute: "2-digit", second: "2-digit" }).format(new Date(seed.mtimeMs)).replace(" ", "T") + "+11:00",
      goals: (plan.goals ?? []).length, verified: counts.verified ?? 0, pending: counts.pending ?? 0,
      refuted_in_seed_knowledge: (plan.seedKnowledge?.refuted ?? []).length,
      snapshot: `snapshots/seeds/${seed.id}/plan.json`,
    });
  }
  for (const seed of seedRecords) seed.loaded_by = runRecords.filter((run) => run.loaded_seed === seed.id).map((run) => run.id);

  const lineage = {
    schema: 1,
    timezone: "Australia/Sydney (AEDT, UTC+11) during this investigation",
    from_scratch_run: existingLineage?.from_scratch_run ?? "erdos-307-20261219-4",
    ancestor_chain_to_run_7: existingLineage?.ancestor_chain_to_run_7 ?? [],
    latest_run: currentRun.id,
    latest_snapshot_id: options.snapshotId,
    runs: runRecords, seeds: seedRecords,
    notes: [
      "Verified counts include intermediate results and restored library lemmas; they do not measure proximity to a solution.",
      "Curated snapshots are prepared and resumed by a human operator.",
      "Only plan.json and frontier.json snapshots are published for historical runs; large history.json files and rotating logs remain in the local working archive.",
      "All JSON snapshots are sanitized to replace local home-directory paths with placeholders.",
    ],
  };
  writeJson(join(repo, "data", "lineage.json"), lineage);
  writeCsv(join(repo, "data", "runs.csv"), runRecords, ["id", "created_at", "updated_at", "loaded_seed", "goals", "verified", "pending", "relations", "strategies", "target_approved", "target_verified", "target_refuted"]);
  writeCsv(join(repo, "data", "seeds.csv"), seedRecords, ["id", "sealed_at_local", "source_run", "goals", "verified", "pending", "refuted_in_seed_knowledge", "loaded_by"]);

  // 5. Replace current proof corpus and regenerate manifest.
  const verifiedDir = join(repo, "proofs", "current", "verified");
  const modulesDir = join(repo, "proofs", "current", "modules");
  const sourceVerifiedDir = join(currentRun.dir, "verified");
  const sourceModulesDir = join(currentRun.dir, "modules");
  rmSync(verifiedDir, { recursive: true, force: true });
  rmSync(modulesDir, { recursive: true, force: true });
  mkdirSync(verifiedDir, { recursive: true });
  mkdirSync(modulesDir, { recursive: true });
  if (!existsSync(sourceVerifiedDir)) throw new Error(`Current run has no verified source directory: ${sourceVerifiedDir}`);
  for (const file of walkFiles(sourceVerifiedDir).filter((p) => p.endsWith(".lean")).sort()) {
    writeFileSync(join(verifiedDir, basename(file)), sanitize(readFileSync(file, "utf8")), "utf8");
  }
  const moduleFiles = [];
  if (existsSync(sourceModulesDir)) {
    for (const file of walkFiles(sourceModulesDir).filter((p) => p.endsWith(".lean")).sort()) {
      const name = basename(file);
      moduleFiles.push(name);
      writeFileSync(join(modulesDir, name), sanitize(readFileSync(file, "utf8")), "utf8");
    }
  }
  const planPath = join(currentRun.dir, "plan.json");
  const environmentPath = join(currentRun.dir, "environment.json");
  writeJson(join(repo, "proofs", "current", "plan.json"), currentPlan);
  if (existsSync(environmentPath)) writeJson(join(repo, "proofs", "current", "environment.json"), JSON.parse(readFileSync(environmentPath, "utf8")));
  // Ensure the run did not change while copying.
  const planAfter = JSON.parse(readFileSync(planPath, "utf8"));
  if (planAfter.updatedAt !== currentPlan.updatedAt) throw new Error("The source run changed during snapshot extraction; retry the publication.");

  const planByName = new Map((currentPlan.goals ?? []).map((g) => [g.name, g]));
  const manifestEntries = [];
  for (const file of readdirSync(verifiedDir).filter((name) => name.endsWith(".lean")).sort()) {
    const text = readFileSync(join(verifiedDir, file), "utf8");
    const stem = file.slice(0, -".lean".length);
    const split = stem.lastIndexOf("-");
    const goalName = split > 0 ? stem.slice(0, split) : stem;
    const tag = split > 0 ? stem.slice(split + 1) : "";
    const goal = planByName.get(goalName);
    const canonical = sha256(text.trim());
    const current = Boolean(goal && goal.status === "verified" && String(goal.sha256 ?? "").startsWith(tag) && canonical === goal.sha256);
    manifestEntries.push({
      goal: goalName,
      file: `proofs/current/verified/${file}`,
      role: current ? "current" : "historical",
      declaration: goalName,
      verified_at: goal?.verifiedAt ?? null,
      goal_status: goal?.status ?? "unknown",
      statement: goal?.statement ?? null,
      statement_sha256: goal ? sha256(String(goal.statement ?? "").trim()) : null,
      plan_source_sha256: goal?.sha256 ?? null,
      canonical_source_sha256: canonical,
      file_sha256: sha256(readFileSync(join(verifiedDir, file))),
      source_tag: tag,
    });
  }
  const currentFiles = manifestEntries.filter((entry) => entry.role === "current");
  const historicalFiles = manifestEntries.filter((entry) => entry.role === "historical");
  const unknownFiles = manifestEntries.filter((entry) => !planByName.has(entry.goal));
  if (unknownFiles.length) throw new Error(`Unmatched verified source files: ${unknownFiles.map((e) => e.goal).join(", ")}`);
  const currentGoalNames = new Set(currentFiles.map((entry) => entry.goal));
  const missingCurrent = currentVerifiedGoals.filter((g) => !currentGoalNames.has(g.name));
  if (missingCurrent.length) throw new Error(`Verified goals missing source files: ${missingCurrent.map((g) => g.name).join(", ")}`);
  if (currentFiles.length !== currentVerifiedGoals.length) throw new Error(`Expected ${currentVerifiedGoals.length} current source files, found ${currentFiles.length}`);
  const manifest = {
    snapshot_id: options.snapshotId,
    snapshot_extracted_local: localTimestamp(),
    snapshot_updated_at: currentPlan.updatedAt,
    goals_recorded: (currentPlan.goals ?? []).length,
    verified_goals: currentVerifiedGoals.length,
    pending_goals: currentStats.pending ?? 0,
    lean_source_files: manifestEntries.length,
    current_sources: currentFiles.length,
    historical_sources: historicalFiles.length,
    mapping_note: "Current entries match the current plan verified source hash. Historical entries are older verified files retained for provenance and are skipped by the default verifier.",
    standard_axioms: ["propext", "Classical.choice", "Quot.sound"],
    entries: manifestEntries,
  };
  writeJson(join(repo, "proofs", "current", "manifest.json"), manifest);

  const loadedSeed = runLoadedSeed.get(currentRun.id);
  const seedRecord = seedRootDirs.find((seed) => seed.id === loadedSeed);
  const seedPlan = seedRecord?.plan;
  const seedVerifiedNames = new Set((seedPlan?.goals ?? []).filter((g) => g.status === "verified").map((g) => g.name));
  const newVerified = loadedSeed && seedPlan ? currentVerifiedGoals.filter((g) => !seedVerifiedNames.has(g.name)).length : null;
  const snapshot = {
    snapshot_id: options.snapshotId, extracted_at_utc: new Date().toISOString(), extracted_local: localTimestamp(),
    source_run: currentRun.id, source_plan_updated_at: currentPlan.updatedAt, loaded_seed: loadedSeed ?? null,
    goals: (currentPlan.goals ?? []).length, verified: currentVerifiedGoals.length, pending: currentStats.pending ?? 0,
    refuted_by_evidence: (currentPlan.goals ?? []).filter((g) => g.refutedBy && g.status !== "verified").length,
    relations: (currentPlan.relations ?? []).length, module_declarations: (currentPlan.moduleDeclarations ?? []).length,
    verified_source_files: manifestEntries.length, current_sources: currentFiles.length, historical_sources: historicalFiles.length,
    new_verified_vs_loaded_seed: newVerified,
    target_approved: currentPlan.targetApproved === true, target_verified: currentPlan.targetVerified === true, target_refuted: currentPlan.targetRefuted === true,
  };
  writeJson(join(repo, "data", "snapshot.json"), snapshot);

  // 6. Regenerate proofs README and README snapshot blocks.
  writeFileSync(join(repo, "proofs", "README.md"), `# Proof artifacts\n\nThis directory contains the exact Lean sources recorded as verified in the current Erdős #307 investigation snapshot (${snapshot.snapshot_id}, extracted ${snapshot.extracted_local}).\n\nThe snapshot has ${snapshot.verified} verified goals represented by ${snapshot.verified_source_files} Lean source files across ${snapshot.current_sources} current and ${snapshot.historical_sources} historical entries.\n\n\n- \`current/verified/\` — verified theorem and refutation sources copied from the archive's \`verified/\` directory. File names use \`<goal>-<sha16>.lean\`.\n- \`current/modules/\` — module-backed proof sources preserved with the active proof workspace.\n- \`current/plan.json\` — plan snapshot describing goals, statuses, parent links, certified relations, blueprint and strategy history.\n- \`current/manifest.json\` — goal/file/SHA-256 mapping and current versus historical role.\n- \`current/environment.json\` — recorded Lean toolchain, Mathlib revision and environment fingerprint.\n- \`current/axiom-audit.json\` — machine-readable audit produced by \`scripts/verify_proofs.py\`.\n\nRun \`python3 scripts/verify_proofs.py --jobs 4\` from the repository root to compile and audit the current sources. Historical entries are skipped by default and can be included with \`--include-historical\`.\n\nVerification requires Lean 4.37.0-rc1 and Mathlib revision \`31ce06eaadf4a200c0e1407c5f10953cf606b8f8\`; see \`current/environment.json\`.\n`, "utf8");

  const readmePath = join(repo, "README.md");
  let readme = readFileSync(readmePath, "utf8");
  const statusText = snapshot.target_verified
    ? "**Status: verified.** The frozen formal target has a verified Lean proof in this snapshot."
    : snapshot.target_refuted
      ? "**Status: refuted.** A formal Lean refutation of the frozen target is recorded in this snapshot."
      : "**Status: unresolved.** The approved formal target has not been proved or refuted in the published snapshot. The verified goal count includes intermediate lemmas, reduced obligations, restored seed knowledge and formally refuted conjectures. It is **not** a measure of proximity to a solution.";
  readme = replaceBlock(readme, "<!-- SNAPSHOT_METADATA_START -->", "<!-- SNAPSHOT_METADATA_END -->", `${statusText}\n\nThe snapshot was extracted on **${snapshot.extracted_local}** from run \`${snapshot.source_run}\`.`);
  const duplicateGoals = Object.entries(Object.groupBy ? Object.groupBy(manifestEntries, (entry) => entry.goal) : manifestEntries.reduce((acc, entry) => { (acc[entry.goal] ??= []).push(entry); return acc; }, {})).filter(([, entries]) => entries.length > 1);
  const duplicateLines = duplicateGoals.flatMap(([goal, entries]) => [
    `- \`${goal}\` has ${entries.length} retained files:`,
    ...entries.map((entry) => `  - ${entry.role}: \`${basename(entry.file)}\``),
  ]);
  const mappingText = duplicateGoals.length
    ? `The snapshot has **${snapshot.verified} verified goals** and **${snapshot.verified_source_files} verified Lean source files**. The extra file(s) are retained historical verified versions:\n\n${duplicateLines.join("\n")}\n\n\`proofs/current/manifest.json\` records each goal name, file, declaration, statement hash, archive source hash, canonical source hash and file SHA-256. Historical entries are skipped by the default verifier and can be included with \`--include-historical\`.`
    : `The snapshot has **${snapshot.verified} verified goals** and **${snapshot.verified_source_files} verified Lean source files**, one current file per goal.\n\n\`proofs/current/manifest.json\` records each goal name, file, declaration, statement hash, archive source hash, canonical source hash and file SHA-256.`;
  readme = replaceBlock(readme, "<!-- SOURCE_MAPPING_START -->", "<!-- SOURCE_MAPPING_END -->", mappingText);
  const note = `> The lineage table below records the state at 23:14 AEDT (960 goals / 815 verified), before the current published snapshot. The machine-readable snapshot files and Lean source dump were captured at ${snapshot.extracted_local}: ${snapshot.goals} goals / ${snapshot.verified} verified${newVerified === null ? "" : `, ${newVerified} new verified goals versus \`${loadedSeed}\``}.`;
  readme = replaceBlock(readme, "<!-- SNAPSHOT_COUNTS_START -->", "<!-- SNAPSHOT_COUNTS_END -->", `| Field | Value |\n|---|---:|\n| Goals recorded | ${snapshot.goals} |\n| Verified goals | ${snapshot.verified} |\n| Pending goals | ${snapshot.pending} |\n| Verified Lean source files | ${snapshot.verified_source_files} (${snapshot.current_sources} current + ${snapshot.historical_sources} historical) |\n| Certified relations | ${snapshot.relations} |\n| Module declarations | ${snapshot.module_declarations} |\n| Target approved | ${snapshot.target_approved ? "yes" : "no"} |\n| Target verified | ${snapshot.target_verified ? "yes" : "no"} |\n| Target refuted | ${snapshot.target_refuted ? "yes" : "no"} |\n| Run state | snapshot at extraction time |\n\n${note}`);
  const inclusionText = [
    `- All ${runRecords.length} retained run archives with a \`plan.json\` and \`frontier.json\`, including abandoned and parallel runs.`,
    `- All ${seedRecords.length} curated seed plans.`,
    `- Exact verified Lean sources from the current run snapshot: ${snapshot.verified_source_files} \`.lean\` files in \`proofs/current/verified/\`. They correspond to ${snapshot.verified} verified goals${duplicateGoals.length ? `; ${duplicateGoals.length} goal(s) have an additional historical file retained for provenance` : ""}. \`proofs/current/manifest.json\` records the mapping and SHA-256 values.`,
    `- ${moduleFiles.length} module source file(s) from the active proof workspace.`,
    "- Machine-readable lineage metadata with timestamps, seed sources, loaded-by relationships and goal counts.",
  ].join("\n");
  if (readme.includes("<!-- REPOSITORY_INCLUSION_START -->") && readme.includes("<!-- REPOSITORY_INCLUSION_END -->")) {
    readme = replaceBlock(readme, "<!-- REPOSITORY_INCLUSION_START -->", "<!-- REPOSITORY_INCLUSION_END -->", inclusionText);
  } else {
    const before = "### What is included\n\n";
    const after = "\n### What is not included";
    const start = readme.indexOf(before);
    const end = readme.indexOf(after, start);
    if (start < 0 || end < 0) throw new Error("README is missing the 'What is included' section");
    readme = `${readme.slice(0, start)}${before}<!-- REPOSITORY_INCLUSION_START -->\n${inclusionText}\n<!-- REPOSITORY_INCLUSION_END -->${readme.slice(end)}`;
  }
  const runSuffix = currentRun.id.replace(/^erdos-307-(?:[a-f0-9]{12}-)?/u, "");
  const escapedSuffix = runSuffix.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const latestRow = new RegExp(`^\\| Run \\| ([^|]+?) \\| \x60…-${escapedSuffix}\x60 \\| ([^|]+?) \\| [^|]+ \\|$`, "mu");
  if (latestRow.test(readme)) {
    readme = readme.replace(latestRow, (_line, time, seed) => `| Run | ${time} | \x60…-${runSuffix}\x60 | ${seed} | ${snapshot.goals} goals / ${snapshot.verified} verified (snapshot ${snapshot.snapshot_id}, ${snapshot.extracted_local}) |`);
  }
  writeFileSync(readmePath, readme, "utf8");

  // 7. Safety scan: no local home path or obvious secret material in tracked files.
  const forbidden = [home, `${home}/`];
  for (const file of walkFiles(repo)) {
    if (file.startsWith(join(repo, ".git"))) continue;
    const rel = relative(repo, file);
    if (rel.startsWith(".lake/")) continue;
    if (!/\.(?:json|md|csv|lean|py|toml|yml|yaml|txt|mjs|js|sh)$/i.test(file)) continue;
    const text = readFileSync(file, "utf8");
    if (forbidden.some((path) => text.includes(path))) throw new Error(`Sanitization failure: local home path found in ${rel}`);
  }

  if (options.verify) {
    console.log(`Running full Lean verification with ${options.jobs} job(s)...`);
    execFileSync("python3", ["scripts/verify_proofs.py", "--jobs", String(options.jobs), "--audit-output", "proofs/current/axiom-audit.json"], { cwd: repo, stdio: "inherit" });
  }

  if (!git(repo, ["status", "--porcelain"])) {
    console.log("No changes to publish.");
    git(repo, ["checkout", "main"]);
    git(repo, ["branch", "-D", branchName], { allowFailure: true });
    process.exit(0);
  }
  git(repo, ["add", "-A"]);
  const commitMessage = `Record Erdős #307 snapshot ${options.snapshotId} from ${snapshot.source_run}\n\nSnapshot metadata: ${snapshot.goals} goals, ${snapshot.verified} verified, ${snapshot.pending} pending, ${snapshot.relations} relation(s).\nPlan updated: ${snapshot.source_plan_updated_at}\n`;
  git(repo, ["commit", "-m", commitMessage]);
  committed = true;
  const commit = git(repo, ["rev-parse", "--short", "HEAD"]);
  console.log(`Committed ${commit} on ${branchName}; ${snapshot.goals} goals, ${snapshot.verified} verified, ${snapshot.verified_source_files} Lean files.`);
  if (options.push) {
    git(repo, ["push", "-u", "origin", branchName]);
    console.log(`Pushed ${branchName} to origin.`);
  }
  if (options.pr) {
    const title = `Publish Erdős #307 snapshot ${options.snapshotId}`;
    const body = `Snapshot from run \`${snapshot.source_run}\`.\n\n- Goals: ${snapshot.goals}\n- Verified: ${snapshot.verified}\n- Pending: ${snapshot.pending}\n- Lean files: ${snapshot.verified_source_files}\n- Plan updated: ${snapshot.source_plan_updated_at}\n\nGenerated by \`scripts/publish-erdos307.mjs\`.\n\nPlease wait for the required \`Verify published proofs\` check and review before merging.`;
    execFileSync("gh", ["pr", "create", "--repo", EXPECTED_REPO, "--base", "main", "--head", branchName, "--title", title, "--body", body], { cwd: repo, stdio: "inherit" });
    console.log("Opened pull request against main.");
  } else if (options.push) {
    console.log("Next: open a pull request and wait for the required verification check; do not merge without review.");
  } else {
    console.log("Next: inspect the commit, run the verifier/CI, then push the branch and open a pull request.");
  }
} catch (error) {
  if (!committed) {
    console.error(`Publication failed: ${error instanceof Error ? error.message : String(error)}`);
    git(repo, ["reset", "--hard", "HEAD"], { allowFailure: true });
    git(repo, ["clean", "-fd"], { allowFailure: true });
    git(repo, ["checkout", "main"], { allowFailure: true });
    git(repo, ["branch", "-D", branchName], { allowFailure: true });
  }
  process.exit(1);
}

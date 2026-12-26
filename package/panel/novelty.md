# Novelty Skeptic Report — `guts-n-player-asynchronous-coalition`

context: subagent (fresh isolated executor session)

- **Target conjecture:** $V_A(n) = 0$ for all $n \ge 4$ in one-shot Continuous Guts Poker (Kevin Buck, Jessica Babyak, Leah Dichter, David Jiang, and Kevin Zumbrun, *Sychronous vs. asynchronous coalitions in multiplayer games, with applications to guts poker*, arXiv:2412.19855, Remark 5.9 & Section 9.1).
- **Role:** Novelty skeptic (three-skeptic V3R1T4S verification panel).
- **Audit date (UTC):** 2026-12-26 (checks conducted 09:44–09:47 UTC).

---

## 1. Primary Status Source (arXiv Live Check)

1. **`https://arxiv.org/abs/2412.19855`** (fetched `2026-12-26T09:44:30.594Z`, HTTP 200)
   - **Title:** *Sychronous vs. asynchronous coalitions in multiplayer games, with applications to guts poker*
   - **Submission history:** `[v1] Wed, 25 Dec 2024 20:33:37 UTC (3,984 KB)` — **v1 only; no v2 or subsequent revision.**
   - **Abstract findings:** Explicitly states that the paper proves the 3-player case (*"answer in the affirmative the open problem posed by Buck-Lee-Platnick-Wheeler-Zumbrun whether the optimal asynchronous coalition value for 3-player guts is equal to the Nash equilibrium value zero"*), with no claim of resolving $n \ge 4$.
2. **`https://arxiv.org/abs/2208.02788`** (fetched `2026-12-26T09:46:34.422Z`, HTTP 200)
   - **Title:** *Continuous guts poker and numerical optimization of generalized recursive games* (Buck, Lee, Platnick, Wheeler, Zumbrun)
   - **Submission history:** `[v1] Thu, 4 Aug 2022`, `[v2] Thu, 6 Oct 2022`, `[v3] Mon, 12 Dec 2022 01:47:16 UTC` — no post-2022 revision.

---

## 2. Literature, Citation, and Web Search (2025–2026)

### arXiv API Queries
- `https://export.arxiv.org/api/query?search_query=all:%22Continuous+Guts%22+OR+all:%222412.19855%22+OR+all:%22asynchronous+coalition%22&max_results=20&sortBy=submittedDate&sortOrder=descending` (fetched `2026-12-26T09:44:30.847Z`, HTTP 200): **2 entries** (`2412.19855v1`, `2208.02788v3`).
- `https://export.arxiv.org/api/query?search_query=au:Zumbrun+AND+(all:guts+OR+all:coalition)&max_results=20&sortBy=submittedDate&sortOrder=descending` (fetched `2026-12-26T09:44:54.322Z`, HTTP 200): **3 entries** (`2412.19855v1`, `2208.02788v3`, `2108.06556v4`).
- `https://export.arxiv.org/api/query?search_query=all:%22guts+poker%22&max_results=20&sortBy=submittedDate&sortOrder=descending` (fetched `2026-12-26T09:46:51.078Z`, HTTP 200): **3 entries** (the same three 2021–2024 papers).
- **Finding:** Zero 2025 or 2026 arXiv preprints on Continuous Guts Poker or asynchronous coalitions in Guts Poker.

### Citation & Scholarly Index APIs
- **OpenCitations** (`https://opencitations.net/index/api/v2/citations/doi:10.48550/arXiv.2412.19855` and `.../arXiv.2208.02788`, fetched `2026-12-26T09:47:13.406Z`, HTTP 200): `[]` (0 citations recorded for both).
- **Crossref** (`https://api.crossref.org/works?query=asynchronous+coalitions+guts+poker&rows=10`, fetched `2026-12-26T09:45:31.608Z`, HTTP 200): 0 relevant works.
- **OpenAlex** (`https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2412.19855` → `W4405955173`, and `.../arXiv.2208.02788` → `W4290055970`, fetched `2026-12-26T09:46:34.526Z`, HTTP 200): both report `cited_by_count: 2`. Attempting to enumerate the citing works via `https://api.openalex.org/works?filter=cites:W4405955173` and `cites:W4290055970` (fetched `2026-12-26T09:46:50Z` and `09:47:00Z`) returned HTTP 429 (shared-IP free daily budget exhausted). Semantic Scholar Graph API (`https://api.semanticscholar.org/graph/v1/paper/ARXIV:2412.19855`, fetched `2026-12-26T09:44:54.010Z`) also returned HTTP 429.
- **Mitigation via targeted web searches** (conducted `2026-12-26T09:44–09:47Z`):
  - Queries covering `"2412.19855"`, `"10.48550/arXiv.2412.19855"`, `"2208.02788" 2025 OR 2026`, `"Sychronous vs. asynchronous coalitions"`, `"Synchronous vs. asynchronous coalitions in multiplayer games"`, `"Continuous Guts" "VA(n)" OR "V_A(n)" OR "asynchronous coalition" proof OR theorem OR lean`, `"Continuous Guts" ("n >= 4" OR "four-player" OR "n-player") coalition 2025 OR 2026`, `"Continuous Guts" (Lean OR Coq OR Isabelle OR formalization OR "formally verified")`, and `"Kevin Zumbrun" (guts OR coalition) (2025 OR 2026)`.
  - **Finding:** Only mirrors/indexers/summaries of `2412.19855v1` (arXiv, alphaXiv, DBLP, arXivDaily, Moonlight) and the earlier 2021–2023 papers/REU report (`2108.06556`, `2208.02788`, `Dichter-Jiang.pdf`) appeared. No 2025 or 2026 paper, preprint, blog post, or formalization proving or refuting $V_A(n) = 0$ for $n \ge 4$ was found.

---

## 3. Zenodo, GitHub, and `elder-plinius/V3R1T4S` Checks

### Zenodo REST API & Web Search
- `https://zenodo.org/api/records?q=2412.19855&size=20` (fetched `2026-12-26T09:44:57.544Z`, HTTP 200): **0 hits**.
- `https://zenodo.org/api/records?q=%22guts%22+AND+%22coalition%22&size=20` (fetched `2026-12-26T09:44:54.524Z`, HTTP 200): **0 hits**.
- `https://zenodo.org/api/records?q=%22asynchronous+coalition%22&size=20` (fetched `2026-12-26T09:45:11.257Z`, HTTP 200): **0 hits**.
- `https://zenodo.org/api/records?q=%22guts+poker%22&size=20` (fetched `2026-12-26T09:45:11.691Z`, HTTP 200): **0 hits**.
- Web search `site:zenodo.org "2412.19855" OR ("Continuous Guts" coalition) OR "asynchronous coalition"`: **0 relevant records**.

### GitHub Repositories, Code, and Issues (Authenticated GitHub Search)
Fetched `2026-12-26T09:45:46Z` and `2026-12-26T09:46:05Z`:
- **Repository search:**
  - `guts coalition`: **0 repos**.
  - `2412.19855`: **0 repos**.
  - `"continuous guts"`: 1 unrelated 2-player simulator from April 2024 (`justshan2/guts-simulator`).
  - `"guts poker"`: 2 unrelated repos (`xjmusil/gutshot-poker`, `xpoes123/guts` — 2-player pygame).
- **Code search:**
  - `"2412.19855"` (13 matches): `elder-plinius/V3R1T4S` problem bank files, `alexander-ra/rlPlanRevised` literature-gap notes (verified `deliverables/finalReview/lit_gaps.md` only summarizes Babyak/Buck/Dichter/Jiang/Zumbrun 2024), `the contributor/anonymous-reserve-gap` charter, arXiv RSS scrapes (`ehijano/rss_fetch`, `prisar/scrape-sk`), and unrelated numeric CSV/data matches.
  - `"asynchronous coalition" guts` (7 matches): only `elder-plinius/V3R1T4S`, `alexander-ra/rlPlanRevised`, and `ehijano/rss_fetch`.
  - `"continuous guts" coalition` (5 matches): only `elder-plinius/V3R1T4S`, `the contributor/anonymous-reserve-gap`, and `ehijano/rss_fetch`.
  - `"guts-n-player-asynchronous-coalition"` (2 matches): only `elder-plinius/V3R1T4S` bank files.
- **Global issue search:** `"2412.19855"`: **0 issues**.

### `elder-plinius/V3R1T4S` PRs & Bank Status
Fetched `2026-12-26T09:45:46Z` and `2026-12-26T09:46:05Z`:
- **Bank entry:** `https://github.com/elder-plinius/V3R1T4S/blob/main/known-unknowns/graphs-games-automata/guts-n-player-asynchronous-coalition.md` lists the problem as open (as of 2026-10-25).
- **PR search (`repo:elder-plinius/V3R1T4S guts`):** 4 PRs total:
  - `#670` (closed, `[bank] guts-four-player-synchronous-value`)
  - `#671` (closed, unmerged, `merged: false`, `[bank] guts-n-player-asynchronous-coalition`) — `https://github.com/elder-plinius/V3R1T4S/pull/671`
  - `#672` (closed, `[bank] guts-weenie-rule-strong-equilibrium`)
  - `#825` (open, `[claim] guts-weenie-rule-strong-equilibrium`, $n=4,5$) — **a different problem**, not `guts-n-player-asynchronous-coalition`.
- **PR search (`repo:elder-plinius/V3R1T4S coalition`):** 3 PRs (`#670`, `#671`, `#672`).
- **Issue search (`repo:elder-plinius/V3R1T4S guts`):** 0 issues.
- **Finding:** Zero merged or open `[claim]` PRs exist for `guts-n-player-asynchronous-coalition`.

---

## 4. Conclusion

No prior proof, counterexample, or formal verification (Lean/Coq/Isabelle) of the conjecture $V_A(n) = 0$ for $n \ge 4$ in one-shot Continuous Guts Poker (arXiv:2412.19855, Remark 5.9 & Section 9.1) was found across arXiv, web search, Zenodo, GitHub, or `elder-plinius/V3R1T4S`. The conjecture remains open and novel.

verdict: PASS

pass: true

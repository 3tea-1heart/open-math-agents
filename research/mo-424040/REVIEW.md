# MO 424040 · Statement review draft

[Existing upstream discussion](https://github.com/lefttosolve2/open-math-agents/issues/375270) · [Pre-filled statement review form](https://github.com/lefttosolve2/open-math-agents/issues/new?template=review-report.yml&title=Review%3A%20mo-424040%20%E2%80%94%20seven%20terms%20do%20not%20specify%20an%20all-length%20recurrence&problem=mo-424040&details=The%20%5Bsource%5D%28https%3A%2F%2Fmathoverflow.net%2Fquestions%2F424040%29%20asks%20for%20efficient%20enumeration%20at%20arbitrary%20lengths.%20%5BOMA.S_mo_424040.main%5D%28https%3A%2F%2Fgithub.com%2Flefttosolve2%2Fopen-math-agents%2Fblob%2Fmain%2Fstatements%2Fmo-424040.lean%23L49%29%20checks%20only%20n%20in%20Finset.Icc%201%207.%20A%20table%20returning%20zero%20thereafter%20would%20pass%20but%20fail%20at%20n%3D8.%20I%20support%20the%20all-length%20321%20target%20in%20%23375270%2C%20keeping%20the%20finite%20values%20as%20tests.%0A%0AFor%20a%20separate%20123%20target%2C%20complementing%20values%20flips%20the%20parity%20offset%20exactly%20at%20even%20lengths.%20At%20n%3D8%20the%20two%20counts%20%28321%2C123%29%20are%20%2822%2C37%29%2C%20while%20at%20n%3D9%20they%20are%20%2844%2C44%29.%20The%20list%20%5B5%2C2%2C3%2C4%2C1%5D%20also%20tests%20nonconsecutive%20indices%3A%20positions%201%2C3%2C5%20form%20a%20321.%0A%0AI%20compared%20direct%20enumeration%2C%20a%20two-FIFO%20scan%20and%20the%20proposed%20compressed%20walk%20through%20n%3D11.%20%5BChecks%5D%28https%3A%2F%2Fgithub.com%2F3tea-1heart%2Fopen-math-agents%2Fblob%2Fc327d6c970e87119c37872d26ec8bb46134ecf61%2Fresearch%2Fmo-424040%2Faudit_offsets.py%29%20%C2%B7%20%5BOutput%5D%28https%3A%2F%2Fgithub.com%2F3tea-1heart%2Fopen-math-agents%2Fblob%2Fc327d6c970e87119c37872d26ec8bb46134ecf61%2Fresearch%2Fmo-424040%2Fverification.txt%29%20%C2%B7%20%5BResearch%20note%5D%28https%3A%2F%2Fgithub.com%2F3tea-1heart%2Fopen-math-agents%2Fblob%2Fc327d6c970e87119c37872d26ec8bb46134ecf61%2Fresearch%2Fmo-424040%2FSHARP.md%29.%20The%20separate%20growth%20estimates%202.304746%20%E2%89%A4%20L%20%E2%89%A4%202.38297578%20are%20outside%20the%20proposed%20equality.%20This%20is%20a%20scope%20review%20of%20the%20existing%20statement%2C%20with%20no%20solved%20claim.%0A%0APrepared%20with%20OpenAI%20Codex.)

Use one route only. The existing thread is the preferred place for the comment below. If filing a formal report instead, select the statement-mismatch finding and confirm independence for the upstream statement after checking the form. This draft is not a receipt.

---

### Scope review and independent tests for both parity offsets

I support using the all-length 321 identity in this thread as the primary target. The [source](https://mathoverflow.net/questions/424040) asks for efficient enumeration. The [current declaration](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-424040.lean) checks seven values. The proposed identity with the fixed, independently defined walk covers all lengths, including the empty permutation. I would keep the seven examples as tests and distinguish correctness of the recurrence from the complexity of an implementation that aggregates equal words.

The source also asks about 123. If this is included, I suggest a separate target. Let $A_d(n)$ count 321-avoiders with $\pi(i)\equiv i+d\pmod 2$. Complementing values changes the offset by $n+1$ modulo 2, so the 123 count should use $A_0(n)$ for odd lengths and $A_1(n)$ for even lengths. This agrees with the offset switch in @mafei-12’s proposed definition. A fixed offset would miss one of these cases.

| n | 321, offset 0 | 321, offset 1 | parity-preserving 123 |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 4 | 2 | 3 | 3 |
| 5 | 3 | 0 | 3 |
| 8 | 22 | 37 | 37 |
| 9 | 44 | 0 | 44 |

One predicate-level regression case is `[5,2,3,4,1]`. It preserves parity and has no decreasing **consecutive** triple, yet positions 1, 3, 5 form a 321. This checks an easy mistake when changing the enumeration.

I compared direct parity-preserving enumeration, an independent two-FIFO scan, and the compressed walk in this thread for every length 0 through 11. [Test code](https://github.com/3tea-1heart/open-math-agents/blob/c327d6c970e87119c37872d26ec8bb46134ecf61/research/mo-424040/audit_offsets.py) · [Output](https://github.com/3tea-1heart/open-math-agents/blob/c327d6c970e87119c37872d26ec8bb46134ecf61/research/mo-424040/verification.txt) · [Two-FIFO interpretation and separate growth estimates](https://github.com/3tea-1heart/open-math-agents/blob/c327d6c970e87119c37872d26ec8bb46134ecf61/research/mo-424040/SHARP.md). As a separate application of the recurrence, the offset-zero walk at cutoff 38 gives a growth lower bound of 2.304746 by integer comparison. The two-queue model gives an upper bound of 2.38297578 for both offsets. These are ancillary estimates, outside the proposed equality. This comment is for scope review only, with no request to mark the problem solved.

Prepared with OpenAI Codex.

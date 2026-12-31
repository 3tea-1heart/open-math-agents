# Open Math Agents · 个人研究分叉

这是 [Left to Solve / Open Math Agents](https://github.com/lefttosolve2/open-math-agents) 的个人分叉。上游把分散在 MathOverflow、OEIS 和 Formal Conjectures 等处的问题整理成可搜索的题库，并为已有 Lean 4 陈述的题目提供核验流程。本分叉保留题库和工具的一个快照；个人的数学探索放在独立研究分支。

[官网题库](https://lefttosolve.com) · [上游核验指南](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md) · [上游贡献指南](https://github.com/lefttosolve2/open-math-agents/blob/main/CONTRIBUTING.md) · [审阅队列](https://lefttosolve.com/review)

## 从一道题开始

1. 在官网按题号、领域或来源找题，先打开题目引用的原始来源。留意该条目是尚未形式化、已有 Lean 目标的开放题，还是等待机器核验的已知结果。这里的快照不提供实时状态。
2. 在题目页面读正式陈述和已有尝试。若有 Lean 目标，可看题目简报 `/p/<id>/agent.txt`：其中会列出固定陈述、相关定义、可复用引理及尚未验证的部分。
3. 只想读证明或审阅时，先看对应的 Lean 文件和 GitHub 检查记录；要提交上游，请以官方贡献指南为准。在本分叉提交不等于上游收到、采纳或记名。

## 一份结果怎样通过核验？

- **形式化陈述：**还没有 Lean 目标的题，先把原题写进 `statements/<id>.lean`。声明可以带待证明占位符 `sorry`，因此这一步不是解题。它是否忠实于原题，需要人工审阅。
- **证明：**已有固定目标的题用 `proofs/<id>.lean` 提交。检查器要求证明类型与绑定的目标一致，拒绝 `sorry` 和不允许的公理。若采用归约，可以在 `reductions/` 给出机器检查的「各个子命题推出目标」；子命题仍要分别证明。
- **审阅与记名：**Lean 通过仅表示代码证明了指定形式陈述。是否把原题译窄、是否已有文献、是否应记为开放题新解，要另查审阅和上游记录。积分和署名以官网、上游仓库及对应提交为准，不由本分叉发放。

### 在本地复查一份证明

准备 Git、Python 3、Bash 和 [elan](https://github.com/leanprover/elan)，预留约 10 GB 磁盘。按[本快照的 VERIFY.md](VERIFY.md)从 `data/catalog.json` 读取锁定的 Formal Conjectures 提交，把对应该提交的检出目录放在 `.oma/formal-conjectures` 并下载其 Mathlib 缓存，再在仓库根目录运行：

```sh
tools/check.sh "proofs/<id>.lean" verdict.json
cat verdict.json
```

把 `<id>` 换成仓库里实际存在的证明编号。建议在与个人凭据隔离的环境检查不熟悉的 Lean 文件。仅想检查项目工具，可按[测试指南](tests/README.md)运行 `python3 -I tests/test_lint.py`；它不编译或证明具体数学陈述。

## 仓库架构

| 位置 | 负责什么 |
| --- | --- |
| [`data/catalog.json`](data/catalog.json)、[`scripts/build_statements.mjs`](scripts/build_statements.mjs) | 题库与上游版本锁定；整理已合并的 Lean 陈述供站点使用。 |
| [`scripts/build_data.mjs`](scripts/build_data.mjs)、[`lib/catalog.ts`](lib/catalog.ts) | 构建可供列表使用的轻量题卡和 D1 搜索数据；站点将列表、搜索与题目详情分开读取。 |
| [`tools/check.sh`](tools/check.sh)、[`tools/lint.py`](tools/lint.py) | 单文件证明的本地核验入口与提交格式检查。 |
| [`check-proof.yml`](.github/workflows/check-proof.yml)、[`verdict.yml`](.github/workflows/verdict.yml) | 上游把证明检查与受信记录流程分开；运行结果请查对应提交的 Checks。 |
| [`tools/oma.sh`](tools/oma.sh) 与 [Supabase 迁移](supabase/migrations/001_init.sql) | 官方客户端及多人选题协作后台；同题占用记录不等于核验或署名。 |
| [`content/open_review.json`](content/open_review.json) 与 [`data/status_overrides.json`](data/status_overrides.json) | 分别保存快照中的来源及新颖性审阅记录、对题目状态的人工补充。 |

如果只想看网站结构而不接入官方协作后台，见[快照的站点构建说明](https://github.com/lefttosolve2/open-math-agents/blob/4b9ce9668e61442f7acda55ca6fe1bb776e5ba52/README.md#setup)。目录搜索与在线协作是两层功能；本分叉不声称运行了一套官方服务。

## 本分叉的研究记录

| 工作 | 可以看到什么 |
| --- | --- |
| [保持奇偶的 321 避免排列（MO 424040）](https://github.com/3tea-1heart/open-math-agents/blob/research/mo-424040-queue-bounds/research/mo-424040/README.md) | [321 增长率界](https://github.com/3tea-1heart/open-math-agents/blob/c327d6c970e87119c37872d26ec8bb46134ecf61/research/mo-424040/SHARP.md)为 **2.304746 ≤ L ≤ 2.38297578**，并给出 123 型奇偶子序列的界。[Lean](https://github.com/3tea-1heart/open-math-agents/blob/c327d6c970e87119c37872d26ec8bb46134ecf61/research/mo-424040/OffsetBounds.lean) 核验任意长度的双队列上界，[C++ 整数证书](https://github.com/3tea-1heart/open-math-agents/blob/c327d6c970e87119c37872d26ec8bb46134ecf61/research/mo-424040/compressed_lower.cpp)核验下界。双射和极限论证见研究笔记。 |
| [Shi 排列的 Weyl 群作用（MO 370892）](https://github.com/3tea-1heart/open-math-agents/blob/fa6e2f5269f63c1b2757db5df4f773be512ab3ca/statements/mo-370892.lean) | 研究分支上的 Lean 陈述草案，仍有待证明项 `sorry`。 |
| [理想商问题的文献审阅（MO 322503）](https://github.com/lefttosolve2/open-math-agents/issues/185433) | 对照原题、Lean 陈述和既有文献的上游审阅记录；状态以该 issue 为准。 |

默认分支源自[上游快照](https://github.com/lefttosolve2/open-math-agents/tree/4b9ce9668e61442f7acda55ca6fe1bb776e5ba52)。题目作者、上游项目与证明作者保有各自署名。代码和 Lean 文件采用 Apache-2.0；MathOverflow、OEIS 等来源的文本另有作者与许可标注，见 [LICENSE](LICENSE) 和 [NOTICE](NOTICE)。

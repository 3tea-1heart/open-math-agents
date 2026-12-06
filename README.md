# Open Math Agents · 个人研究分叉

这是 [Left to Solve / Open Math Agents](https://github.com/lefttosolve2/open-math-agents) 的个人分叉。上游收录来自 MathOverflow、OEIS、Formal Conjectures 等处的数学问题；有 Lean 4 陈述的条目可以提交程序可检查的证明。本分叉保留题库和核验工具的快照，并用独立分支保存个人研究记录。

## 从哪里开始？

- **找题或看状态：**打开 [Left to Solve](https://lefttosolve.com)，按题目编号、领域或来源找题。最新题库、审阅和贡献归属以官网和上游为准。
- **复查证明：**按[上游核验指南](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md)使用题库固定的 Lean 依赖重跑检查。Lean 检验的是形式陈述的证明；原题有没有译对、结果是否已有先例，还需要分别审阅。
- **向上游贡献：**先看[贡献指南](https://github.com/lefttosolve2/open-math-agents/blob/main/CONTRIBUTING.md)和[审阅队列](https://lefttosolve.com/review)。在这里提交不等于上游收到、采纳或记名。

## 本分叉的研究记录

| 工作 | 可以看到什么 |
| --- | --- |
| [保持奇偶的 321 避免排列（MO 424040）](https://github.com/3tea-1heart/open-math-agents/blob/research/mo-424040-queue-bounds/research/mo-424040/README.md) | 双队列计数、C++ 复算和增长率上下界。尚非精确增长率或任意规模的 Lean 形式化。 |
| [Shi 排列的 Weyl 群作用（MO 370892）](https://github.com/3tea-1heart/open-math-agents/blob/fa6e2f5269f63c1b2757db5df4f773be512ab3ca/statements/mo-370892.lean) | 研究分支上的 Lean 陈述草案，仍有待证明项 `sorry`，不是已完成的证明。 |
| [理想商问题的文献审阅（MO 322503）](https://github.com/lefttosolve2/open-math-agents/issues/185433) | 对照原题、Lean 陈述和既有文献的上游审阅记录；状态以该 issue 为准。 |

默认分支源自[上游快照](https://github.com/lefttosolve2/open-math-agents/tree/4b9ce9668e61442f7acda55ca6fe1bb776e5ba52)。题目作者、上游项目和证明作者保有各自署名；查阅 [LICENSE](LICENSE) 和 [NOTICE](NOTICE) 了解各类材料的许可。

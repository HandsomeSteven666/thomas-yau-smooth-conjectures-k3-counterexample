# Thomas–Yau 猜想的公开进展与反例范围

**检索截至 2026 年 12 月 24 日。** 我在可访问的论文、预印本、GitHub 公开文件与研究机构公开目录中，没有发现可核验的、已经给出一般形式完整解决的独立报告。这个文献判断与本目录新写的反例稿分开。后者是研究结果候选，尚未经独立同行评审。关于允许奇异代表的一般范畴版本，现有材料仍支持按开放问题处理。

## Neves 反例究竟覆盖哪一条

| 命题 | 对初值或对象的要求 | 结论与现有证据 |
|---|---|---|
| Neves 文中列出的简化猜想 | 紧致嵌入，Maslov 类为零 | 预言全时光滑并收敛。[Neves 定理 6.1、注 1.3(1)](https://arxiv.org/pdf/1009.1083#page=3) 以有限时间奇点否定。Neves 将此表述归于 Mu-Tao Wang。 |
| Neves 定义 1.1 后的流稳定猜想 | 初值几乎校准，且通过所列分解检验，因子也几乎校准 | [注 1.3(4)](https://arxiv.org/pdf/1009.1083#page=3) 说明从特殊代表出发所构造的初值不满足几乎校准。新稿定理 1 的初值相位振幅可任意小，满足两项检验。 |
| Thomas–Yau 猜想 7.3 | 分次拉格朗日，对全部所述分次连通和满足 (7.1) 或 (7.2) | [期刊版第 1076、1101 页](https://archive.intlpress.com/site/pub/files/_fulltext/journals/cag/2002/0010/0005/CAG-2002-0010-0005-a008.pdf#page=27) 明确处理光滑对象，要求在原哈密顿同位类中收敛。新稿主例没有这类分解，类内也没有光滑特殊代表。 |
| Thomas 猜想 5.2 | 按分次连通和与相位次序定义的稳定性 | [定义 5.1 及猜想 5.2](https://arxiv.org/pdf/math/0104196#page=25) 是存在性与稳定性的等价。新稿反驳光滑解释下从稳定到存在的方向。唯一性本身未被反驳。 |
| Joyce 猜想 3.2、3.34 | 扩充 Fukaya 范畴，允许浸入、奇异支撑，流可手术，极限可为积分流 | [原文第 24、51 页](https://arxiv.org/pdf/1401.4949#page=24)。新稿排除了只允许光滑浸入代表的强化，给出奇异代表的必要支撑。允许一般奇异代表时，仍缺少支撑上的范畴对象与同构。 |
| Yang Li 的版本 | 精确 Stein 背景、无障碍且相位有定量约束等 | [论文第 5 节](https://arxiv.org/abs/2203.01467) 的假设与紧 K3 情形不同。本构造不作裁决。 |

另需区分 Neves 2007 年的[零 Maslov 类论文第 4 节](https://arxiv.org/abs/math/0608399)。那里的确有相位振幅任意小的非紧例子，背景为复欧氏空间。表中有关非几乎校准的说明限于 2013 年紧流形论文中从特殊代表出发的构造。

更精确地说，Neves 在 2013 年证明的是对每个嵌入曲面都能在同一哈密顿同位类里找到一个会在有限时间形成奇点的初值。取原曲面为特殊拉格朗日，则光滑特殊代表当然还在该类中。本目录的主例给出一个哈密顿同位类，稳定性通过所有原文分解检验，整个类中都无光滑特殊代表。这两个量词的差别是区分两项结果的关键。

两项结果还能合用。新稿第 6.3 节把 Neves 定理用于同一个不可分解类。由于不可分解性对全类成立，另选出的新初值通过原文的分解检验且有限时间形成奇点。它是否几乎校准没有保证。对显式的小相位初值，若流全时保持光滑嵌入，第 7 节证明必趋于尖点纤维且曲率无界。

## 近期最值得核查的报告

| 时间 | 文献和核查位置 | 实际范围 |
|---|---|---|
| 2026-12-23 | [Lambert、Wood，2612.39686v1](https://arxiv.org/abs/2612.39686v1) | 研究余齐性一的几乎校准流的奇点，另有群作用、有界几何和增长假设。 |
| 2026-12-11 修订 | [Fan，2602.03041v3，猜想 1.1、定理 1.3](https://arxiv.org/pdf/2602.03041v3#page=2) | 作者在复述可容许奇异代表的 Joyce 版本后明确称其大部分仍开放。定理作用在有乘积型停止条件的复代数环面部分包裹 Fukaya 范畴。 |
| 2026-11-12 | [Kapota、Solomon，2611.17282v1，定理 1.3、1.5、1.13](https://arxiv.org/abs/2611.17282v1) | 最易由摘要误判。定理 1.13 假设对每个旋转都成立的猜想 1.1、1.2、1.4 和分裂生成。文中给出二维实环面的相关结果，第 1.3 节注明部分平滑和扰动论证留待配套论文。 |
| 2026-09-30 | [Stoppa，2609.39554v1，定理 3.7](https://arxiv.org/abs/2609.39554v1) | 限于特定的 K3 拉格朗日球面，假设足够强的同调镜像对称性质。另有 [环簇情形](https://arxiv.org/abs/2505.07228) 和 [三维截面](https://arxiv.org/abs/2508.17709)。 |
| 2026-02-17 | [Székelyhidi，2602.15771v1，定理 2、注 4](https://arxiv.org/pdf/2602.15771v1#page=3) | 在紧 Calabi–Yau 曲面上构造相位振幅任意小、哈密顿同位于特殊代表而形成有限时间颈缩的初值。回答 Neves 注 1.3(5) 的问题。定理陈述没有给出对所有分解的流稳定性。第 14 页使用结点纤维，本文用尖点。 |

另外，[Ochoa Flores 的 Kummer K3 流](https://arxiv.org/abs/2609.34923) 给出收敛到特殊球面的例子，[Stolarski、Su 的奇点构造](https://arxiv.org/abs/2607.03152) 在复欧氏空间中控制爆破速率，[后续工作](https://arxiv.org/abs/2611.06248) 区分了平均曲率有界与第二基本形式有界。相关的唯一性与流奇点论文也不能单独推出一般存在性。例如 [Li 的定量唯一性](https://arxiv.org/abs/2207.08047)、[Imagi 的广义唯一性](https://arxiv.org/abs/2012.14647) 和 [Su、Tsai、Wood 的无限时间奇点](https://arxiv.org/abs/2401.02228)。

## 检索和复查记录

- **arXiv** 用 Thomas-Yau、Thomas–Yau、Thomas--Yau、Thomas and Yau 作名称查询，并按 special Lagrangian、Lagrangian mean curvature、Fukaya、Bridgeland、flow-stable、counterexample、K3 等组合补查。名称组合返回 22 条，不能覆盖只在正文出现相关词的论文。归档的 [21 组查询](checks/arxiv-queries.tsv) 包含方法文献与宽泛查询，[去重清单](checks/arxiv-search.tsv) 有 339 个带版本号的条目。最宽的一组仅取最近 200 条。该表是元数据候选集，全文核查集中在上表、原始猜想与证明用到的结果上。
- **其他文献入口** 交叉检索 [zbMATH](https://zbmath.org/)、[Crossref](https://search.crossref.org/)、[DataCite](https://commons.datacite.org/)、[OpenAIRE](https://explore.openaire.eu/)、[INSPIRE](https://inspirehep.net/)、[HAL](https://hal.science/)、[OSF Preprints](https://osf.io/preprints/)、[OpenReview](https://openreview.net/)、[Preprints.org](https://www.preprints.org/)、MathOverflow 和 ResearchGate 可访问页面。标题或索引无命中不排除有未入库的手稿。Zenodo 返回 403，viXra 返回 406，OpenAlex 和 Semantic Scholar 的批量查询遇到 429，均不计作已排除。
- **GitHub** 检索公开仓库与文件，使用猜想名的三种连接号、多种关键词组合以及组织限定。见[命中记录和固定提交链接](checks/github-search.tsv)。命中包括 [Kapota–Solomon 论文的自动转发](https://github.com/ukunuparupa/DailyArxivMDFiles/blob/d3f19633192ef31a631adafee73fc4a3b98d6bb3/arXiv/2026-11-14/2611.17282v1.md)、[Stoppa 环簇演讲转录](https://github.com/simon-dedeo/ias-transcripts/blob/e717d20c6a17fd3e683bd71a63a39df121b97552/readable/LaTeX/jacopo-stoppa-a-toric-case-of-the-thomas-yau-conjecture.tex) 和 [blowup-search 摘录](https://github.com/ravanova/blowup-search/blob/6ac490fc77bb371a67987152c87081626f2660ae/writeup/data/p2_route_trig_v1.json)。未找到足以核验一般解答的新证明。索引未必收录扫描件、较大文件、非默认分支和近期提交。
- **OpenAI** 由[官方数学进展页](https://openai.com/index/sharing-ai-progress-in-mathematics/)追踪到 [openai/math](https://github.com/openai/math)。组织限定的 special Lagrangian 命中包括 Strong Hyperkähler SYZ 和 hypersymplectic 四流形变形两组手稿。它们涉及特殊拉格朗日纤维或变形理论，未找到一般 Thomas–Yau 定理。
- **Google 和 DeepMind** 检索 [Google Research](https://research.google/pubs/)、[DeepMind](https://deepmind.google/research/publications/)、[Aletheia](https://github.com/google-deepmind/superhuman/tree/main/aletheia) 与相关形式化仓库。[VarifoldMetric.lean](https://github.com/google-deepmind/formal-papers/blob/6dd67a89b48d42cb9023f599d9554b65ef5cd032/PaperLib/MeasureTheory/Geometric/VarifoldMetric.lean) 中的 Thomas–Yau 是 Li 定量唯一性的参考文献。仅凭形式化文件里的题名不能推出本猜想已被证明。
- **Anthropic** 检查[公开研究目录](https://www.anthropic.com/research)、站点地图以及 [anthropics](https://github.com/anthropics) 组织限定的 GitHub 检索，未找到对应手稿。三家机构的非公开工作不在可核实范围内。

## 复核新稿时的几个要点

1. 先核对 [Thomas 原文第 24–26 页](https://arxiv.org/pdf/math/0104196#page=24) 与 [Thomas–Yau 原文第 2、25–26 页](https://arxiv.org/pdf/math/0104197#page=25)。把等价关系改成 Fukaya 范畴同构，或允许奇异初始因子，都会改变要证的命题。
2. 重点检查第 2、5 节。退化扭量变形保持纤维，改变了整类中满足拉格朗日必要条件的集合。排除所有相对连通和要用到嵌入、分次、手术的局部性，以及 [Entov–Verbitsky 定理 1.1](https://arxiv.org/abs/2105.05971) 或独立的 [Smirnov 定理 1(2)](https://arxiv.org/abs/2211.00620)。主例最终复曲面射影，辛类无理。第 9 节另给整辛类例子，对两项均非零荷的体积检验作结论。
3. 第 3、4 节消掉的是局部原形式的两个实周期，逐时为零。检查脚本另用两条直线弦复算，解析证明不依赖浮点数。
4. 第 6 节在固定哈密顿同位类内比较任一候选光滑特殊代表和越来越靠近尖点的成员。第 7 节的收敛结论有全时光滑嵌入这一前提。第 10 节把范畴假设单列，主反例不依赖该节。
5. [逐项复核记录](review-zh.md)给出原文页码、修订依据与各项结论的适用范围。检索和手稿自审分开记录，手稿尚未经独立同行评审。

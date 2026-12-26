import ColumnZhuRankStableForce
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
variable {M N:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)
set_option maxHeartbeats 5000000

include Z W in
/-- The fixed stable minimum descends to a genuine limit-rank
window. No ordinal or trace is presumed old: their literal
preimages follow from the rank bound and old-R typed support.
Earlier competitors are reflected using the SAME trace formula
at their actual checked index. -/
theorem zhu_rank_stable_minimum (d:ZhuStableDeck M)(d':ZhuStableDeck N)(j:FullMap M N)
    {m V:N.Domain}(rank:ZhuRankRange W j m V)
    (r:j.map d.R=d'.R)(x:j.map d.x=d'.x)(f:j.map d.f=d'.f)(g:j.map d.g=d'.g)
    (forward:∀q,Below_d N d'.P d'.L d'.P q d'.p→∃v:ZhuRankJointGeneric Z W d d' j,v.G' q)
    (back:∀q,Below_d M d.P d.L d.P q d.p→∃v:ZhuRankJointGeneric Z W d d' j,v.G q)
    {β X:N.Domain}(βm:N.mem β V)(least:ZhuDeckLeast zhuCertTraceFormula d' β X):
    ∃a B,j.map a=β∧j.map B=X∧ZhuDeckLeast zhuCertTraceFormula d a B:=by
  obtain ⟨a,ae⟩:=(rank.range β).mp βm
  obtain ⟨B,be⟩:=zhu_rank_range_subset W j rank (r.symm ▸ least.1.2.1.1)
  have oa:M.IsOrdinal a:=(KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP W) j.map j.inj j.full).mpr (ae.symm ▸ least.1.1)
  have tr:M.MemberSubset B d.R:=by
    intro u ub
    exact j.mem.mp (r.symm ▸ least.1.2.1.1 _ (be ▸ j.mem.mpr ub))
  have fixed:ZhuFixedWitness B d.R d.x d.f d.g:=by
    refine ⟨tr,(fixed_truth_shared W Z j d.R d.x d.f d.g B).mpr ?_⟩
    rw [r,x,f,g,be]
    exact least.1.2.1.2
  have fo:=zhu_rank_stable_force_equiv Z W d d' j forward back a B
  have forced:ZhuStableForce zhuCertTraceFormula d.P d.L d.b d.p d.τ d.a a B:=fo.mpr (by rw [ae,be];exact least.1.2.2)
  refine ⟨a,B,ae,be,⟨oa,fixed,forced⟩,?_⟩
  intro a0 a0a B0 c
  have ord0:N.IsOrdinal (j.map a0):=(KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP W) j.map j.inj j.full).mp c.1
  have sub:N.MemberSubset (j.map B0) d'.R:=r ▸ (image_subset_iff_l j.map j.inj j.full).mpr c.2.1.1
  have truth:ZhuFixedWitness (j.map B0) d'.R d'.x d'.f d'.g:=by
    refine ⟨sub,?_⟩
    rw [←r,←x,←f,←g]
    exact (fixed_truth_shared W Z j d.R d.x d.f d.g B0).mp c.2.1.2
  exact least.2 (j.map a0) (ae ▸ j.mem.mpr a0a) (j.map B0)
    ⟨ord0,truth,(zhu_rank_stable_force_equiv Z W d d' j forward back a0 B0).mp c.2.2⟩
#print axioms zhu_rank_stable_minimum
end UltimateL.RouteCol

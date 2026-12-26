import UBDerivedFiniteAttractor
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem vp_mathias_dense_finite_rank {w F X U P L D : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F) (ult : Maximal_d (ℳ:=M) X U)
    (cc : FilterZF.Cc_d w X U)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q)
    (dense : Dense_set_d M P L P D) :
    ∃ E B Q r P₁ G,RankedULarge Z F X U E B Q w r ∧
      (∀ t x s,ChoiceNext E t x s ↔ M.mem t F ∧ M.mem x X ∧ M.mem s F ∧ Fseq_end_d J w s t x) ∧
      (∀ t,M.mem t B ↔ M.mem t F ∧ ∃ p,M.mem p D ∧ ∃ C,KPair_d M p t C ∧ MathiasTree Z w F X U t C) ∧
      (∀ t,M.mem t F → M.mem t Q)∧
      M.IsPowerSetOf P₁ F∧M.IsSetFunctionFromTo J G w P₁∧
      (∀ a C,Rd_entry_d a C G→LargeStep (M:=M) F X U E B G a C)∧
      (∀ t,M.mem t Q↔M.mem t F∧∃ a,M.mem a w∧AttrAt (M:=M) G a t) := by
  obtain ⟨E,er⟩:=mathias_next_graph Z hw space
  obtainₛ B,br:=⟪t ∈ F | ∃ p ∈ D,∃ C,kpair0_sat_l(p,t,C) ∧ MathiasTree(w,F,X,U,t,C)⟫
  obtain ⟨P₁,G,Q,r,pow,gf,step,qr,rank⟩:=vp_finite_large_attractor Z hw ult cc (fun t x s v ts tv=>
    fseq_end_rebuild_l J Z.1 ((er t x s).mp ts).2.2.2 ((er t x v).mp tv).2.2.2)
  refine ⟨E,B,Q,r,P₁,G,rank,er,br,?_,pow,gf,step,qr⟩
  intro t tf
  apply Classical.byContradiction
  intro nt
  obtain ⟨C,tree,avoid⟩:=mathias_avoid_tree Z hw space ult er rank tf nt
  obtain ⟨p,pair⟩:=J.total t C
  have pp:=(pc p).mpr ⟨t,C,pair,tree⟩
  obtain ⟨q,qp,qD⟩:=dense.2 p pp (fun eq=>KP.mem_irrefl_d K P (eq ▸ pp))
  obtain ⟨_,_,u,V,t',C',qpair,ppair,tu,vc⟩:=(order q p).mp qp.2.2
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pair ppair
  obtain ⟨u',V',qpair',qtree⟩:=(pc q).mp qp.1
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M qpair qpair'
  have ub:=(br u).mpr ⟨qtree.1,q,qD,V,qpair,qtree⟩
  exact avoid u (vc u qtree.2.1) tu (rank.includesBad u qtree.1 ub)

#print axioms vp_mathias_dense_finite_rank
end UltimateL.HODSeat.RelativeDegree.Vopenka

import UltimateL_WoodinGHBoundedInterpolation
import UltimateL_WoodinHCNameQuery

/-! Partial trees need only classify pairs for which both coordinates
have rank below a common cut. The cuts need not have an internal list
of chosen witnesses. The forward direction is restriction of a tree;
the converse includes collection, choice, and simultaneous assembly. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.Remark44.Bounded

/-- Same conclusion, definitionally, as ∃ κ, κ is ordinal and
GhOrdinaryProjection Z w κ T. -/
def GhPositiveTree (w T : M.Domain) : Prop :=
  ∃ κ, M.IsOrdinal κ ∧ ∃ Q H S, M.IsCartesianProduct J Q w κ ∧
    Fseq_space_d J w Q H ∧ Tree_d (M:=M) H S ∧
      ∀ c, Fn0_d w w c → (Tp_projection_d J w w Q H S c ↔ M.mem c T)

def GhPairCutTree (w R f g F T α : M.Domain) : Prop :=
  ∃ κ Q H S, M.IsOrdinal κ ∧ M.IsCartesianProduct J Q w κ ∧
    Fseq_space_d J w Q H ∧ Tree_d (M:=M) H S ∧
    ∀ u v c p q, M.mem u R → M.mem v R → GhCodePair w f g u v c →
      Rd_entry_d u p F → Rd_entry_d v q F → M.mem p α → M.mem q α →
      (Tp_projection_d J w w Q H S c ↔ M.mem c T)

theorem gh_positive_tree_iff_pair_cuts {w R f g F T ζ : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (cf : M.IsCofinality J w ζ) (rank : M.IsSetFunctionFromTo J F R ζ) :
    GhPositiveTree Z w T ↔ ∀ α, M.mem α ζ → GhPairCutTree Z w R f g F T α := by
  constructor
  · rintro ⟨κ,ok,Q,H,S,pQ,fs,st,law⟩ α _
    exact ⟨κ,Q,H,S,ok,pQ,fs,st,fun _ _ c _ _ _ _ code _ _ _ _ => law c code.1⟩
  intro loc
  obtain ⟨b,co⟩ := cf.2.1
  have oz := co.1.1
  have dom := co.2.1.1.1
  obtainₛ L,lu := ⟪w ∪ R⟫
  obtainₛ X,_rel,rd := ⟪i,x ∈ L | ∃ α ∈ ζ, rd_entry0_sat_l(i,α,b) ∧
    ∃ u ∈ R, ∃ v ∈ R, ∃ p ∈ α, ∃ q ∈ α, GhCodePair(w,f,g,u,v,x) ∧
      rd_entry0_sat_l(u,p,F) ∧ rd_entry0_sat_l(v,q,F)⟫ using J
  have cover x (xr : M.mem x R) :
      ∃ k, M.mem k w ∧ ∀ i, M.mem i w → M.mem k i → Rd_entry_d i x X := by
    have fx := fn0_of_function_l K ((real.2 x).mp xr)
    obtain ⟨u,cu⟩ := cp0_exists_l K fx idx.fst
    obtain ⟨v,cv⟩ := cp0_exists_l K fx idx.snd
    have ux := (real.2 u).mpr (fn0_function_l K cu.1)
    have vx := (real.2 v).mpr (fn0_function_l K cv.1)
    have pack : GhCodePair w f g u v x := ⟨fx,fun _ _ _ _ _ _ _ _ iu iv ix =>
      ⟨(cu.value_l fx idx.fst ix).mp iu,(cv.value_l fx idx.snd ix).mp iv⟩⟩
    obtain ⟨p,pz,up⟩ := rank.2.2 u ux
    obtain ⟨q,qz,vq⟩ := rank.2.2 v vx
    obtain ⟨a,az,le,le'⟩ : ∃ a, M.mem a ζ ∧ (a=p ∨ M.mem p a) ∧ (a=q ∨ M.mem q a) := by
      rcases KP.ordinal_trichotomy_l K (oz.mem pz) (oz.mem qz) with eq|pq|qp
      · exact ⟨q,qz,.inl eq.symm,.inl rfl⟩
      · exact ⟨q,qz,.inr pq,.inl rfl⟩
      · exact ⟨p,pz,.inl rfl,.inr qp⟩
    obtain ⟨V,vr,uv⟩ := co.2.2.1.2.2
    obtain ⟨c,cc,ac⟩ := (uv a).mp az
    obtain ⟨k,kc⟩ := (vr c).mp cc
    have kw := (dom.2.2 k).mpr ⟨c,kc⟩
    refine ⟨k,kw,?_⟩
    intro i iw ki
    obtain ⟨α,iα⟩ := (dom.2.2 i).mp iw
    have αz := co.2.2.2 i iw α iα
    have cα := co.2.1.2 k kw i iw ki c α kc iα
    have lt := (oz.mem αz).transitive
    have aα := lt c cα a ac
    have pα := le.elim (fun eq => eq ▸ aα) (fun pa => lt a aα p pa)
    have qα := le'.elim (fun eq => eq ▸ aα) (fun qa => lt a aα q qa)
    exact (rd i x).mpr ⟨(lu i).mpr (.inl iw),(lu x).mpr (.inr xr),α,αz,iα,
      u,ux,v,vx,p,pα,q,qα,pack,up,vq⟩
  unfold GhPositiveTree
  suffices ∃ η Q H S, M.IsOrdinal η ∧ M.IsCartesianProduct J Q w η ∧
      Fseq_space_d J w Q H ∧ Tree_d (M:=M) H S ∧ ∀ c, Fn0_d w w c →
        (Tp_projection_d J w w Q H S c ↔ M.mem c T) by
    obtain ⟨η,Q,H,S,oη,rest⟩ := this
    exact ⟨η,oη,Q,H,S,rest⟩
  refine gh_bounded_interpolation Z real.1 dc idx
    (fun c cf => cover c ((real.2 c).mpr (fn0_function_l K cf))) ?_
  intro i iw
  obtain ⟨α,iα⟩ := (dom.2.2 i).mp iw
  obtain ⟨κ,Q,H,S,ok,pQ,fs,st,law⟩ := loc α (co.2.2.2 i iw α iα)
  refine ⟨κ,ok,Q,H,S,pQ,fs,st,?_⟩
  intro c _ ic
  obtain ⟨_,_,a,_,ia,u,ur,v,vr,p,pa,q,qa,pack,up,vq⟩ := (rd i c).mp ic
  obtain rfl := dom.2.1.2 i α a iα ia
  exact law u v c p q ur vr pack up vq pa qa

/-- It even suffices to supply interpolants at unboundedly many cuts,
without coherent choices or agreement outside their respective cuts. -/
theorem gh_positive_tree_of_unbounded_pair_cuts {w R f g F T ζ : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (cf : M.IsCofinality J w ζ) (rank : M.IsSetFunctionFromTo J F R ζ)
    (cof : ∀ α, M.mem α ζ → ∃ β, M.mem β ζ ∧ M.MemberSubset α β ∧
      GhPairCutTree Z w R f g F T β) : GhPositiveTree Z w T := by
  apply (gh_positive_tree_iff_pair_cuts Z real dc idx cf rank).mpr
  intro α az
  obtain ⟨β,_,sub,κ,Q,H,S,ok,pQ,fs,st,law⟩ := cof α az
  exact ⟨κ,Q,H,S,ok,pQ,fs,st,fun u v c p q ur vr code up vq pa qa =>
    law u v c p q ur vr code up vq (sub p pa) (sub q qa)⟩

#print axioms gh_positive_tree_iff_pair_cuts
#print axioms gh_positive_tree_of_unbounded_pair_cuts
end UltimateL.Intro.RankMarker

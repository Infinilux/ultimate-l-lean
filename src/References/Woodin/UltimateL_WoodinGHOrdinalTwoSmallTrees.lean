import UltimateL_WoodinGHOrdinalGameTrees
import UltimateL_WoodinGHMartinLexAlphabet
import UltimateL_WoodinGHSuslinNarrow
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedFiberProjection

/-! The two sides of the continuous-preimage ordinal game really have
bounded *ordinal* alphabets. Neither the pointwise modulus of the payoff
map nor its graph is taken as an extra ordinal label. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem relabel {α Q Y C E f j : M.Domain} (cc : M.IsCartesianProduct J C α Q)
    (ce : M.IsCartesianProduct J E α Y) (bij : M.IsSetBijectionFromTo J f Q Y)
    (cj : CoordInj Z α Q Y C E f j) : M.IsSetBijectionFromTo J j C E := by
  refine ⟨cj.inj,?_⟩
  intro v ve
  obtain ⟨a,ha,y,hy,ay⟩ := (ce v).mp ve
  obtain ⟨q,hq,qy⟩ := bij.2 y hy
  obtain ⟨u,au⟩ := J.total a q
  have uc := (cc u).mpr ⟨a,ha,q,hq,au⟩
  exact ⟨u,uc,(cj.graph u v).mpr ⟨uc,ve,a,q,y,au,ay,qy⟩⟩

private theorem left_iff {α Q Y C E f j w b c x : M.Domain} (cj : CoordInj Z α Q Y C E f j)
    (bf : M.IsSetFunctionFromTo J b w C) (bc : Fseq_recode_d J j b c) :
    M.IsLeftFunctionProjection J x b w α ↔ M.IsLeftFunctionProjection J x c w α := by
  have same (i a : M.Domain) :
      (∃ u q, Rd_entry_d i u b ∧ J.Codes u a q) ↔ (∃ v p, Rd_entry_d i v c ∧ J.Codes v a p) := by
    constructor
    · rintro ⟨u,q,iu,uq⟩
      obtain ⟨v,_,uv⟩ := cj.inj.1.2.2 u (bf.output_mem_of_pairMember iu)
      obtain ⟨_,_,a',q',p,uq',vp,_⟩ := (cj.graph u v).mp uv
      obtain ⟨rfl,rfl⟩ := J.injective uq uq'
      exact ⟨v,p,(bc.2 i v).mpr ⟨u,iu,uv⟩,vp⟩
    · rintro ⟨v,p,iv,vp⟩
      obtain ⟨u,iu,uv⟩ := (bc.2 i v).mp iv
      obtain ⟨_,_,a',q,p',uq,vp',_⟩ := (cj.graph u v).mp uv
      obtain ⟨rfl,rfl⟩ := J.injective vp vp'
      exact ⟨u,q,iu,uq⟩
  exact ⟨fun h => ⟨h.1,fun i a => (h.2 i a).trans (same i a)⟩,
    fun h => ⟨h.1,fun i a => (h.2 i a).trans (same i a).symm⟩⟩

private theorem ordinal_rechart {α Q Y C E f j w S S' U U' : M.Domain}
    (hw : M.IsOmega w) (cj : CoordInj Z α Q Y C E f j) (bj : M.IsSetBijectionFromTo J j C E)
    (old : Fseq_space_d J w C S) (new : Fseq_space_d J w E S') (pull : Tr_pull_d J j S U' U) (x : M.Domain) :
    Tp_projection_d J w α E S' U' x ↔ Tp_projection_d J w α C S U x := by
  constructor
  · rintro ⟨c,cf,cb,cl⟩
    obtain ⟨g,gi,inv⟩ := ZF.exists_inverseBijectionWithPairs Z J bj
    obtain ⟨b,bf,back⟩ := ZF.fseq_compose_l J Z gi.1.1 cf
    have bc : Fseq_recode_d J j b c := by
      refine ⟨cf.1.1,fun i v => ⟨?_,?_⟩⟩
      · intro iv
        obtain ⟨u,_,vu⟩ := gi.1.1.2.2 v (cf.output_mem_of_pairMember iv)
        exact ⟨u,(back.2 i u).mpr ⟨v,iv,vu⟩,(inv v u).mp vu⟩
      · rintro ⟨u,iu,uv⟩
        obtain ⟨v',iv',vu⟩ := (back.2 i u).mp iu
        exact bj.1.1.1.2 u v' v ((inv v' u).mp vu) uv ▸ iv'
    exact ⟨b,bf,(pull.branch_l J Z hw bj.1.1 old new bf bc).mpr cb,(left_iff Z cj bf bc).mpr cl⟩
  · rintro ⟨b,bf,bb,bl⟩
    obtain ⟨c,cf,bc⟩ := ZF.fseq_compose_l J Z bj.1.1 bf
    exact ⟨c,cf,(pull.branch_l J Z hw bj.1.1 old new bf bc).mp bb,(left_iff Z cj bf bc).mp bl⟩

/-- Bounded ordinal version of ordinary Suslin for a payoff on α^ω, not
just the special α=ω. -/
def GhOrdinalSmallTree (w α θ A : M.Domain) : Prop :=
  ∃ η C H T, M.mem η θ ∧ M.IsCartesianProduct J C α η ∧ Fseq_space_d J w C H ∧ Tree_d H T ∧
    ∀ x, Fn0_d w α x → (Tp_projection_d J w α C H T x ↔ M.mem x A)

theorem gh_ordinal_small_pullback {w α P R F θ B A δ : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (pfn : M.IsFunctionSpace J P w α)
    (cont : GhOrdinalContinuous w α P R F) (pre : GhOrdinalPreimage P B F A)
    (ord : M.IsOrdinal δ) (proj : GhOrdinaryProjection Z w δ B) : GhOrdinalSmallTree Z w α θ A := by
  obtain ⟨δ',dt,Q,H,T,pair,old,_tree,hit⟩ := gh_small_suslin_projection Z real th ord proj
  obtain ⟨C,S,U,cc,ss,ut,project⟩ := gh_ordinal_pullback_tree Z real pfn cont pre pair old hit
  obtain ⟨η,f,et,chart⟩ := gh_martin_input_first_alphabet Z real th dt pair
  obtain ⟨E,ce⟩ := ZF.exists_cartesianProduct Z J α η
  obtain ⟨S',s'⟩ := ZF.fseq_space_exists_l J Z real.1 E
  obtain ⟨j,cj⟩ := exists_coord_inj Z cc ce chart.1.1
  have bj := relabel Z cc ce chart.1 cj
  obtain ⟨U',u',pull⟩ := td_fiber_tree_image_l Z ss s' ut bj
  exact ⟨η,E,S',U',et,ce,s',u',fun x xf => (ordinal_rechart Z real.1 cj bj ss s' pull x).trans (project x xf)⟩

/-- For an actual SCS payoff, both sides of the ordinal game are bounded
ordinal trees in the same model and the two sets partition *every* play. -/
theorem gh_ordinal_two_small_trees {w α P R F θ B : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (pfn : M.IsFunctionSpace J P w α)
    (cont : GhOrdinalContinuous w α P R F) (two : GhTwoSuslin Z w R B) :
    ∃ A N, GhOrdinalPreimage P B F A ∧
      (∀ x, M.mem x N ↔ M.mem x P ∧ ¬M.mem x A) ∧
      GhOrdinalSmallTree Z w α θ A ∧ GhOrdinalSmallTree Z w α θ N := by
  obtain ⟨_,D,δ,δ',neg,ord,pos,ord',no⟩ := two
  obtain ⟨A,pa⟩ := gh_ordinal_preimage_exists Z P B F
  obtain ⟨N,pn⟩ := gh_ordinal_preimage_exists Z P D F
  refine ⟨A,N,pa,?_,gh_ordinal_small_pullback Z real th pfn cont pa ord pos,
    gh_ordinal_small_pullback Z real th pfn cont pn ord' no⟩
  intro x
  constructor
  · intro xn
    have xp := pn.1 x xn
    obtain ⟨v,vd,xv⟩ := (pn.2 x xp).mp xn
    refine ⟨xp,fun xa => ?_⟩
    obtain ⟨u,ub,xu⟩ := (pa.2 x xp).mp xa
    obtain rfl := (fn0_function_l K cont.1).1.2 x v u xv xu
    exact ((neg v).mp vd).2 ub
  · rintro ⟨xp,notA⟩
    obtain ⟨u,ur,xu⟩ := cont.1.2.1 x xp
    exact (pn.2 x xp).mpr ⟨u,(neg u).mpr ⟨ur,fun ub => notA ((pa.2 x xp).mpr ⟨u,ub,xu⟩)⟩,xu⟩

#print axioms gh_ordinal_two_small_trees
end UltimateL.Intro.RankMarker

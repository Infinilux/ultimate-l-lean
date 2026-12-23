import YesMetaZFC.SetTheory.Collapse.OrdinalParameter
import UltimateL_WoodinGHHullCountableRoot
import UltimateL_WoodinGHTinyJoint

/-! A large ordinal can be in the range of the elementary map without
being fixed. Its preimage is countable and retains the chosen initial segment. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

variable {A Z' c d n m N W r α θ : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)
variable {δ β γ Ω Z₀ d' l' u' v' : M.Domain}

include hw dc in
set_option maxHeartbeats 2400000 in
theorem gh_move_hull (tx : M.TransitiveSet X) (ta : M.TransitiveSet A)
    (ax : M.MemberSubset A X) (small : M.CardinalLessOrEqual J A w)
    (oq : M.IsOrdinal q) (qx : M.mem q X) :
    ∃ B j r, GhHullMap Z w X A B j ∧ M.mem r B ∧ Rd_entry_d r q j ∧
      M.IsOrdinal r ∧ M.MemberSubset r q ∧ M.CardinalLessOrEqual J r w ∧
        ∀ y, M.mem y A → (M.mem y r ↔ M.mem y q) := by
  obtainₛ P,ins := ⟪A ∪ {q}⟫
  have px : M.MemberSubset P X := by
    intro y yp
    rcases (ins y).mp yp with ya|rfl
    · exact ax y ya
    exact qx
  obtain ⟨c,R,model,read⟩ := smdl_membership_l J Z ⟨q,qx⟩
  obtain ⟨N,d,S,sub,pn,⟨f,inj⟩,elem⟩ := gh_countable_elementary Z hw dc model
    ⟨q,(ins q).mpr (.inr rfl)⟩ px (ZF.countable_insert_l J Z hw small ins)
  obtain ⟨B,F,j,e,T,tb,iso,bij,inv,mem,emb⟩ :=
    selem_collapse_l Z hw tx ⟨model,read⟩ sub elem
  have an : M.MemberSubset A N := fun a h => pn a ((ins a).mpr (.inl h))
  have fixes (a) (h : M.mem a A) : M.mem a B ∧ Rd_entry_d a a F := by
    obtain ⟨y,yb,ay⟩ := iso.function.2.1 a (an a h)
    obtain rfl := mc_fixed_transitive_l P₀ ta an h (iso.toMc_map_d.canonical_l P₀ tb ay)
    exact ⟨yb,ay⟩
  have bs := ZF.exists_compositionInjection Z J bij.1 inj
  have map : GhHullMap Z w X A B j := ⟨tb,bs,fun a h => (fixes a h).1,
    fun a h => (inv a a).mpr (fixes a h).2,e,T,c,R,mem,⟨model,read⟩,emb⟩
  obtain ⟨r,rb,qr⟩ := iso.function.2.1 q (pn q ((ins q).mpr (.inr rfl)))
  obtain ⟨ord,le⟩ := mc_value_ordinal_bound_l P₀ oq (iso.toMc_map_d.canonical_l P₀ tb qr)
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z J (tb r rb)
  obtain ⟨_,bj⟩ := bs
  exact ⟨B,j,r,map,rb,(inv q r).mpr qr,ord,le,ZF.exists_compositionInjection Z J inc bj,
    fun y ya => (iso.member y q y r (fixes y ya).2 qr).symm⟩

include Z hw in
theorem gh_move_support (tx : M.TransitiveSet X) (px : M.mem p X)
    (ph : Kh_counted_d w p) (od : M.IsOrdinal δ) (sd : M.CardinalLessOrEqual J δ w)
    (dx : M.MemberSubset δ X) :
    ∃ A, M.TransitiveSet A ∧ M.MemberSubset A X ∧ M.CardinalLessOrEqual J A w ∧
      M.mem p A ∧ M.MemberSubset δ A := by
  obtain ⟨C,tc,cs,pc,_⟩ := gh_hull_support Z hw ph ph
  obtainₛ D,join := ⟪C ∪ δ⟫
  have td : M.TransitiveSet D := by
    intro a ad y ya
    exact (join y).mpr (((join a).mp ad).imp (fun h => tc a h y ya)
      (fun h => od.transitive a h y ya))
  obtainₛ A,cut := ⟪y ∈ D | y ∈ X⟫
  have ad : M.MemberSubset A D := fun y h => ((cut y).mp h).1
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z J ad
  obtain ⟨_,ds⟩ := ZF.countable_union_two_l J Z hw cs sd join
  refine ⟨A,?_,fun y h => ((cut y).mp h).2,ZF.exists_compositionInjection Z J inc ds,
    (cut p).mpr ⟨(join p).mpr (.inl pc),px⟩,fun y h => (cut y).mpr ⟨(join y).mpr (.inr h),dx y h⟩⟩
  intro a aa y ya
  exact (cut y).mpr ⟨td a (ad a aa) y ya,tx a ((cut a).mp aa).2 y ya⟩

#print axioms gh_move_hull
#print axioms gh_move_support
end UltimateL.Intro.RankMarker

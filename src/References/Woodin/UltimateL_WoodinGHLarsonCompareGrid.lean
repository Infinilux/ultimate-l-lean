import UltimateL_WoodinGHLarsonCompareSubstitute
import YesMetaZFC.SetTheory.Ord.Code.Sequence

/-! An actual bounded ordinal grid on which to build the finite
comparison circuit. Internal natural tags are just addressing
parameters; their order proofs do not assume a standard ω. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₀" => ZF.modelsKP W
local_alias "J" => kp_pair_l K₀

set_predicate GhLarsonCmpAddress / ghLarsonCmpAddress_m (k a b p) in M using I :=
  ⟪∃ c, oc_pair_sat_l(a,b,c) ∧ oc_pair_sat_l(k,c,p)⟫

theorem gh_larson_cmp_address_exists {k a b : M.Domain}
    (ok : M.IsOrdinal k) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) :
    ∃ p, GhLarsonCmpAddress Z k a b p := by
  obtain ⟨c,ab⟩ := oc_pair_exists_l I Z oa ob
  obtain ⟨p,kp⟩ := oc_pair_exists_l I Z ok (oc_pair_types_l I Z ab).2.2
  exact ⟨p,c,ab,kp⟩

theorem gh_larson_cmp_address_unique {k a b p q : M.Domain}
    (hp : GhLarsonCmpAddress Z k a b p) (hq : GhLarsonCmpAddress Z k a b q) : p=q := by
  obtain ⟨c,ab,kp⟩ := hp
  obtain ⟨d,ad,kq⟩ := hq
  obtain rfl := oc_pair_unique_l I Z ab ad
  exact oc_pair_unique_l I Z kp kq

theorem gh_larson_cmp_address_inj {k a b l c d p : M.Domain}
    (hp : GhLarsonCmpAddress Z k a b p) (hq : GhLarsonCmpAddress Z l c d p) :
    k=l ∧ a=c ∧ b=d := by
  obtain ⟨q,ab,kq⟩ := hp
  obtain ⟨r,cd,lr⟩ := hq
  obtain ⟨kl,rfl⟩ := oc_pair_injective_l I Z kq lr
  exact ⟨kl,oc_pair_injective_l I Z ab cd⟩

theorem gh_larson_cmp_address_full_push {k a b p : N.Domain}
    (h : GhLarsonCmpAddress W k a b p) :
    GhLarsonCmpAddress Z (e.map k) (e.map a) (e.map b) (e.map p) := by
  obtain ⟨c,ab,kp⟩ := h
  exact ⟨e.map c,oc_pair_image_l W Z e.map e.inj e.full ab,oc_pair_image_l W Z e.map e.inj e.full kp⟩

include Z in
theorem gh_larson_cmp_tags_exists {w : M.Domain} (hw : M.IsOmega w) :
    ∃ (B : M.Domain) (t : Fin 8 → M.Domain), M.IsOrdinal B ∧
      (∀ i, M.mem (t i) B ∧ M.mem (t i) w) ∧ Function.Injective t ∧
      (∀ i j, i<j → M.mem (t i) (t j)) := by
  classical
  let A := {a : M.Domain // M.mem a w}
  obtain ⟨z,_,zw⟩ := hw.1.1
  let succ (a : A) : A := ⟨Classical.choose (hw.1.2 a.val a.property),
    (Classical.choose_spec (hw.1.2 a.val a.property)).2⟩
  let t₀ : Nat → A := fun n => Nat.rec ⟨z,zw⟩ (fun _ a => succ a) n
  have step n : M.mem (t₀ n).val (t₀ (n+1)).val :=
    (Classical.choose_spec (hw.1.2 (t₀ n).val (t₀ n).property)).1.predecessor_mem
  have grow : ∀ j i, i<j → M.mem (t₀ i).val (t₀ j).val := by
    intro j
    induction j with
    | zero => intro i ij; exact (Nat.not_lt_zero _ ij).elim
    | succ j ih =>
      intro i ij
      have le : i≤j := Nat.le_of_lt_succ ij
      rcases Nat.eq_or_lt_of_le le with rfl|lt
      · exact step _
      · exact (hw.members_areOrdinals K _ (t₀ (j+1)).property).transitive _ (step j) _ (ih i lt)
  let t (i : Fin 8) := (t₀ i.val).val
  refine ⟨(t₀ 8).val,t,hw.members_areOrdinals K _ (t₀ 8).property,
    fun i => ⟨grow 8 i.val i.isLt,(t₀ i.val).property⟩,?_,fun i j h => grow j.val i.val h⟩
  intro i j eq
  rcases Nat.lt_trichotomy i.val j.val with lt|same|gt
  · have ij : M.mem (t i) (t j) := grow j.val i.val lt
    rw [eq] at ij
    exact (KP.mem_irrefl_d K (t j) ij).elim
  · exact Fin.ext same
  · have ji : M.mem (t j) (t i) := grow i.val j.val gt
    rw [← eq] at ji
    exact (KP.mem_irrefl_d K (t i) ji).elim

def GhLarsonCmpGrid (B δ X : M.Domain) : Prop :=
  ∀ p, M.mem p X ↔ ∃ k, M.mem k B ∧ ∃ a, M.mem a δ ∧ ∃ b, M.mem b δ ∧
    GhLarsonCmpAddress Z k a b p

set_predicate GhLarsonCmpGridKey / ghLarsonCmpGridKey_m (r B δ p) in M using Z, I :=
  ⟪∃ k ∈ B, ∃ a ∈ δ, ∃ b ∈ δ, ∃ q, kpair0_sat_l(r,k,q) ∧
    kpair0_sat_l(q,a,b) ∧ GhLarsonCmpAddress(k,a,b,p)⟫

theorem gh_larson_cmp_grid_exists {B δ : M.Domain} (bo : M.IsOrdinal B) (od : M.IsOrdinal δ) :
    ∃ X ν, M.IsOrdinal ν ∧ M.MemberSubset X ν ∧ GhLarsonCmpGrid Z B δ X := by
  obtainₛ D,dd := ⟪δ × δ⟫ using I
  obtainₛ Q,qq := ⟪B × D⟫ using I
  obtainₛ X,xx := ⟪r ∈ Q ↦ p | GhLarsonCmpGridKey(r,B,δ,p)⟫ using I
  case unique =>
    rintro r p p' _ ⟨k,_,a,_,b,_,q,rq,ab,code⟩
      ⟨k',_,a',_,b',_,q',rq',ab',code'⟩
    obtain ⟨rfl,rfl⟩ := I.injective rq rq'
    obtain ⟨rfl,rfl⟩ := I.injective ab ab'
    exact gh_larson_cmp_address_unique Z code code'
  case total =>
    intro r rq
    obtain ⟨k,kb,q,qd,pr⟩ := (qq r).mp rq
    obtain ⟨a,ad,b,bd,ab⟩ := (dd q).mp qd
    obtain ⟨p,code⟩ := gh_larson_cmp_address_exists Z (bo.mem kb) (od.mem ad) (od.mem bd)
    exact ⟨p,k,kb,a,ad,b,bd,q,pr,ab,code⟩
  have grid : GhLarsonCmpGrid Z B δ X := by
    intro p
    constructor
    · rintro px
      obtain ⟨_,_,k,kb,a,ad,b,bd,_,_,_,code⟩ := (xx p).mp px
      exact ⟨k,kb,a,ad,b,bd,code⟩
    · rintro ⟨k,kb,a,ad,b,bd,code⟩
      obtain ⟨q,ab⟩ := I.total a b
      obtain ⟨r,rq⟩ := I.total k q
      exact (xx p).mpr ⟨r,(qq r).mpr ⟨k,kb,q,(dd q).mpr ⟨a,ad,b,bd,ab⟩,rq⟩,
        k,kb,a,ad,b,bd,q,rq,ab,code⟩
  obtainₛ Xset,ys := ⟪{X}⟫
  obtain ⟨ν,oo,bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) Xset
  refine ⟨X,ν,oo,fun p pX => bound X ((ys X).mpr rfl) p pX ?_,grid⟩
  obtain ⟨_,_,_,_,_,_,_,_,kp⟩ := (grid p).mp pX
  exact (oc_pair_types_l I Z kp).2.2

theorem gh_larson_cmp_grid_full {B δ X : N.Domain} (bo : N.IsOrdinal B) (od : N.IsOrdinal δ)
    (grid : GhLarsonCmpGrid W B δ X) : GhLarsonCmpGrid Z (e.map B) (e.map δ) (e.map X) := by
  intro p
  constructor
  · intro px
    obtain ⟨p₀,p₀x,rfl⟩ := (e.full X p).mp px
    obtain ⟨k,kb,a,ad,b,bd,code⟩ := (grid p₀).mp p₀x
    exact ⟨e.map k,e.mem.mpr kb,e.map a,e.mem.mpr ad,e.map b,e.mem.mpr bd,
      gh_larson_cmp_address_full_push Z W e code⟩
  · rintro ⟨k,kb,a,ad,b,bd,code⟩
    obtain ⟨k₀,k₀b,rfl⟩ := (e.full B k).mp kb
    obtain ⟨a₀,a₀d,rfl⟩ := (e.full δ a).mp ad
    obtain ⟨b₀,b₀d,rfl⟩ := (e.full δ b).mp bd
    obtain ⟨p₀,pc⟩ := gh_larson_cmp_address_exists W (bo.mem k₀b) (od.mem a₀d) (od.mem b₀d)
    have eq := gh_larson_cmp_address_unique Z (gh_larson_cmp_address_full_push Z W e pc) code
    exact eq ▸ e.mem.mpr ((grid p₀).mpr ⟨k₀,k₀b,a₀,a₀d,b₀,b₀d,pc⟩)

#print axioms gh_larson_cmp_tags_exists
#print axioms gh_larson_cmp_grid_exists
#print axioms gh_larson_cmp_grid_full
end UltimateL.Intro.RankMarker

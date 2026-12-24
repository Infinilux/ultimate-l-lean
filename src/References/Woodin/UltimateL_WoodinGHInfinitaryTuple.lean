import UltimateL_WoodinGHInfinitaryFields

/-! A binary join of sets of ordinals and its exact inverse in any
full inner model. In particular, the bound used for separation is not
an extra parameter of the decoding formula. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

set_predicate GhOrdSlice / ghOrdSlice_m (t C A) in M using I :=
  ⟪∀ i, i ∈ A ↔ ∃ j ∈ C, oc_pair_sat_l(t,i,j)⟫

set_predicate GhOrdDuo / ghOrdDuo_m (z w C A B) in M using Z, Z.1, I :=
  ⟪GhOrdSlice(z,C,A) ∧ GhOrdSlice(w,C,B)⟫

theorem gh_duo_unique {z w C A B D E : M.Domain} (a : GhOrdDuo Z z w C A B)
    (b : GhOrdDuo Z z w C D E) : A=D ∧ B=E :=
  ⟨Z.1.eq_of_same_members _ _ fun i => (a.1 i).trans (b.1 i).symm,
   Z.1.eq_of_same_members _ _ fun i => (a.2 i).trans (b.2 i).symm⟩

private theorem tag {A z : M.Domain} (oz : M.IsOrdinal z) (ord : GhAllOrd (M:=M) A) :
    ∃ D, ∀ j, M.mem j D ↔ ∃ i, M.mem i A ∧ Oc_pair_d I z i j := by
  obtainₛ D,law,f,_ff,_fr := ⟪i ∈ A ↦ j | oc_pair_sat_l(z,i,j)⟫ using I
  case total => exact fun i ia => oc_pair_exists_l I Z oz (ord i ia)
  case unique => exact fun _ _ _ _ a b => oc_pair_unique_l I Z a b
  exact ⟨D,law⟩

theorem gh_duo {w z A B : M.Domain} (hw : M.IsOmega w) (zw : M.mem z w)
    (a : GhAllOrd (M:=M) A) (b : GhAllOrd (M:=M) B) :
    ∃ C, GhAllOrd (M:=M) C ∧ GhOrdDuo Z z w C A B := by
  have ne : z≠w := fun h => KP.mem_irrefl_d K w (h ▸ zw)
  obtain ⟨U,cu⟩ := tag Z (hw.members_areOrdinals K z zw) a
  obtain ⟨V,cv⟩ := tag Z (hw.isOrdinal K) b
  obtainₛ C,cc := ⟪U ∪ V⟫
  refine ⟨C,?_,?_,?_⟩
  · intro j jc
    rcases (cc j).mp jc with u|v
    · obtain ⟨_,_,p⟩ := (cu j).mp u
      exact (oc_pair_types_l I Z p).2.2
    · obtain ⟨_,_,p⟩ := (cv j).mp v
      exact (oc_pair_types_l I Z p).2.2
  · intro i
    constructor
    · intro ia
      obtain ⟨j,h⟩ := oc_pair_exists_l I Z (hw.members_areOrdinals K z zw) (a i ia)
      exact ⟨j,(cc j).mpr (.inl ((cu j).mpr ⟨i,ia,h⟩)),h⟩
    · rintro ⟨j,jc,h⟩
      rcases (cc j).mp jc with u|v
      · obtain ⟨k,ka,p⟩ := (cu j).mp u
        exact (oc_pair_injective_l I Z p h).2 ▸ ka
      · obtain ⟨_,_,p⟩ := (cv j).mp v
        exact (ne (oc_pair_injective_l I Z h p).1).elim
  · intro i
    constructor
    · intro ib
      obtain ⟨j,h⟩ := oc_pair_exists_l I Z (hw.isOrdinal K) (b i ib)
      exact ⟨j,(cc j).mpr (.inr ((cv j).mpr ⟨i,ib,h⟩)),h⟩
    · rintro ⟨j,jc,h⟩
      rcases (cc j).mp jc with u|v
      · obtain ⟨_,_,p⟩ := (cu j).mp u
        exact (ne (oc_pair_injective_l I Z p h).1).elim
      · obtain ⟨k,kb,p⟩ := (cv j).mp v
        exact (oc_pair_injective_l I Z p h).2 ▸ kb

private theorem pull_slice (inner : Im_d e.map) {t C : N.Domain} {A : M.Domain}
    (h : GhOrdSlice Z (e.map t) (e.map C) A) :
    ∃ a, e.map a=A ∧ GhOrdSlice W t C a := by
  have ord : GhAllOrd (M:=M) A := by
    intro i ia
    obtain ⟨_,_,p⟩ := (h i).mp ia
    exact (oc_pair_types_l I Z p).2.1
  obtain ⟨τ,ot,sub⟩ := gh_field_bound Z ord
  obtain ⟨d,rfl⟩ := inner.ord τ ot
  have iff' i : M.mem (e.map i) A ↔ ∃ j, N.mem j C ∧ Oc_pair_d J t i j := by
    constructor
    · intro ia
      obtain ⟨j,jc,p⟩ := (h _).mp ia
      have oo := KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full (a:=t)
      obtain ⟨u,pu⟩ := oc_pair_exists_l J W (oo.mpr (oc_pair_types_l I Z p).1)
        ((KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr (ord _ ia))
      obtain rfl := oc_pair_unique_l I Z p (oc_pair_image_l W Z e.map e.inj e.full pu)
      exact ⟨u,e.mem.mp jc,pu⟩
    · rintro ⟨j,jc,p⟩
      exact (h _).mpr ⟨_,e.mem.mpr jc,oc_pair_image_l W Z e.map e.inj e.full p⟩
  obtainₛ a,ca := ⟪i ∈ d | ∃ j ∈ C, oc_pair_sat_l(t,i,j)⟫ using J
  have law : GhOrdSlice W t C a := fun i => (ca i).trans
    ⟨And.right,fun p => ⟨e.mem.mp (sub _ ((iff' i).mpr p)),p⟩⟩
  refine ⟨a,?_,law⟩
  apply Z.1.eq_of_same_members
  intro y
  constructor
  · intro ya
    obtain ⟨i,ia,rfl⟩ := (e.full a y).mp ya
    exact (iff' i).mpr ((law i).mp ia)
  · intro ya
    obtain ⟨i,_,rfl⟩ := (e.full d y).mp (sub y ya)
    exact e.mem.mpr ((law i).mpr ((iff' i).mp ya))

theorem gh_duo_pull (inner : Im_d e.map) {z w C : N.Domain} {A B : M.Domain}
    (h : GhOrdDuo Z (e.map z) (e.map w) (e.map C) A B) :
    ∃ a b, e.map a=A ∧ e.map b=B ∧ GhOrdDuo W z w C a b := by
  obtain ⟨a,ea,ha⟩ := pull_slice Z W e inner h.1
  obtain ⟨b,eb,hb⟩ := pull_slice Z W e inner h.2
  exact ⟨a,b,ea,eb,ha,hb⟩

#print axioms gh_duo_pull
end UltimateL.Intro.RankMarker

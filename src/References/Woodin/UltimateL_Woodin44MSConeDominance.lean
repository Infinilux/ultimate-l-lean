import UltimateL_Woodin44MSMinimumLabels
/-! Actual MS minimum labels depend monotonically on the active
candidate cone at the named node. Unlike the wellfounded-cone
fragment, this holds also for infinite bad candidate towers. -/
namespace UltimateL.Woodin44.MSCandidate
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

set_predicate MSConeIndex / msConeIndex_m (L e t₀ i) in M :=
  ⟪∃ t ∈ L, rd_entry0_sat_l(t,i,e) ∧ t₀ ⊆ t⟫
set_predicate MSHybridPick / msHybridPick_m (L e t₀ f g i a) in M :=
  ⟪rd_entry0_sat_l(i,a,f) ∨ (MSConeIndex(L,e,t₀,i) ∧ rd_entry0_sat_l(i,a,g))⟫
set_predicate MSHybridMin / msHybridMin_m (L e t₀ f g i a) in M :=
  ⟪MSHybridPick(L,e,t₀,f,g,i,a) ∧ ∀ b ∈ a, ¬MSHybridPick(L,e,t₀,f,g,i,b)⟫

include Z in
private theorem hybrid_le {Λ L e t₀ f g i a b : M.Domain}
    (ord : M.IsOrdinal Λ) (aΛ : M.mem a Λ)
    (bΛ : M.mem b Λ) (ha : MSHybridMin L e t₀ f g i a) (hb : MSHybridPick L e t₀ f g i b) :
    a=b ∨ M.mem a b := by
  rcases KP.ordinal_trichotomy_l K (ord.mem aΛ) (ord.mem bΛ) with eq|lt|gt
  · exact .inl eq
  · exact .inr lt
  · exact (ha.2 b gt hb).elim

include Z in
/-- Preserve all actual checks while lowering values inside one fixed
forward candidate cone. A solution for y is used within the cone,
provided every x-ready node there is also y-ready. The root and all
children stay in the same fixed source menu and chart. -/
theorem ms_cone_hybrid {w P Q T Pool L e θ C J Λ x y t₀ f g : M.Domain}
    (ord : M.IsOrdinal Λ)
    (number : M.IsSetInjectionFromTo I e L w)
    (charts : Rq_pool_quotients_d Z w P θ Pool C J)
    (fx : MSSolution w P Q T Pool e θ J Λ x f)
    (gy : MSSolution w P Q T Pool e θ J Λ y g)
    (inclusion : ∀ t n U i, Rq_ready_d w P Q T Pool e w x t n U i →
      M.MemberSubset t₀ t → Rq_ready_d w P Q T Pool e w y t n U i) :
    ∃ h, MSSolution w P Q T Pool e θ J Λ x h ∧
      ∀ i a, Rd_entry_d i a h → MSHybridMin L e t₀ f g i a := by
  obtainₛ (point) h,hf,read := ⟪i ∈ w ↦ a ∈ Λ | MSHybridMin(L,e,t₀,f,g,i,a)⟫ using I
  case value =>
    intro i iw
    obtain ⟨a,aΛ,ia⟩ := fx.1.2.1 i iw
    obtainₛ S,rd := ⟪b ∈ Λ | MSHybridPick(L,e,t₀,f,g,i,b)⟫
    obtain ⟨b,bS,lb⟩ := KP.mem_minimal_exists_d K ⟨a,(rd a).mpr ⟨aΛ,.inl ia⟩⟩
    obtain ⟨bΛ,hp⟩ := (rd b).mp bS
    have min : MSHybridMin L e t₀ f g i b := ⟨hp,fun d db hd =>
      lb d ((rd d).mpr ⟨ord.transitive b bΛ d db,hd⟩) db⟩
    refine ⟨b,bΛ,min,fun c cm => ?_⟩
    have cΛ : M.mem c Λ := cm.1.elim (fun cf => (fx.1.bound_l cf).2) (fun cg => (gy.1.bound_l cg.2).2)
    rcases KP.ordinal_trichotomy_l K (ord.mem bΛ) (ord.mem cΛ) with eq|lt|gt
    · exact eq
    · exact (cm.2 b lt min.1).elim
    · exact (min.2 c gt cm.1).elim
  have mn i a (ia : Rd_entry_d i a h) := ((read i a).mp ia).2
  have cone {t i} (ti : Rd_entry_d t i e) : MSConeIndex L e t₀ i ↔ M.MemberSubset t₀ t := by
    refine ⟨?_,fun sub => ⟨t,number.1.input_mem_of_pairMember ti,ti,sub⟩⟩
    rintro ⟨u,_,ui,sub⟩
    exact number.2 u t i ui ti ▸ sub
  refine ⟨h,⟨fn0_of_function_l K hf,?_,?_⟩,mn⟩
  · intro t n U i r a ia
    rcases (mn i a ia).1 with fa|⟨ic,ga⟩
    · exact fx.2.1 t n U i r a fa
    · exact gy.2.1 t n U i (inclusion t n U i r ((cone r.2.1).mp ic)) a ga
  · intro t t' n m U V i j r r' succ sub a b ia jb
    have jw := hf.input_mem_of_pairMember jb
    rcases (mn i a ia).1 with fa|⟨ic,ga⟩
    · obtain ⟨v,vΛ,jv⟩ := fx.1.2.1 j jw
      have le : b=v ∨ M.mem b v := hybrid_le Z ord (hf.output_mem_of_pairMember jb) vΛ
        (mn j b jb) (.inl jv)
      exact ms_child_label_lower Z charts (fx.2.2 t t' n m U V i j r r' succ sub a v fa jv) le
    · have tc := (cone r.2.1).mp ic
      have t'c : M.MemberSubset t₀ t' := fun p pp => sub p (tc p pp)
      have jc := (cone r'.2.1).mpr t'c
      obtain ⟨v,vΛ,jv⟩ := gy.1.2.1 j jw
      have le : b=v ∨ M.mem b v := hybrid_le Z ord (hf.output_mem_of_pairMember jb) vΛ
        (mn j b jb) (.inr ⟨jc,jv⟩)
      exact ms_child_label_lower Z charts (gy.2.2 t t' n m U V i j
        (inclusion t n U i r tc) (inclusion t' m V j r' t'c) succ sub a v ga jv) le

include Z in
theorem ms_cone_minimum_le {w P Q T Pool L e θ C J Λ x y t₀ i f g a b : M.Domain}
    (ord : M.IsOrdinal Λ)
    (number : M.IsSetInjectionFromTo I e L w) (ti : Rd_entry_d t₀ i e)
    (charts : Rq_pool_quotients_d Z w P θ Pool C J)
    (fx : MSSolution w P Q T Pool e θ J Λ x f) (gy : MSSolution w P Q T Pool e θ J Λ y g)
    (ia : Rd_entry_d i a f) (ib : Rd_entry_d i b g)
    (ma : MSMinimumAt w P Q T Pool e θ J Λ x i a)
    (inclusion : ∀ t n U j, Rq_ready_d w P Q T Pool e w x t n U j →
      M.MemberSubset t₀ t → Rq_ready_d w P Q T Pool e w y t n U j) :
    a=b ∨ M.mem a b := by
  obtain ⟨h,hs,min⟩ := ms_cone_hybrid Z ord number charts fx gy inclusion
  obtain ⟨d,dΛ,id⟩ := hs.1.2.1 i (fx.1.bound_l ia).1
  have db := hybrid_le Z ord dΛ (gy.1.bound_l ib).2 (min i d id)
    (.inr ⟨⟨t₀,number.1.input_mem_of_pairMember ti,ti,fun _ h => h⟩,ib⟩)
  have ad : a=d ∨ M.mem a d := by
    rcases KP.ordinal_trichotomy_l K (ord.mem (fx.1.bound_l ia).2) (ord.mem dΛ) with eq|lt|gt
    · exact .inl eq
    · exact .inr lt
    · exact (ma.2 d gt ⟨h,hs,id⟩).elim
  exact ad.elim (fun eq => eq.symm ▸ db) (fun lt =>
    db.elim (fun eq => .inr (eq ▸ lt))
      (fun db' => .inr ((ord.mem (gy.1.bound_l ib).2).transitive d db' a lt)))

#print axioms ms_cone_hybrid
#print axioms ms_cone_minimum_le
end UltimateL.Woodin44.MSCandidate

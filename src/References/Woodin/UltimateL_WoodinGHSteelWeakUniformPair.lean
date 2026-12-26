import UltimateL_WoodinGHSteelWeakBooleanClosure

/-! Common named-pair factory: the same ground pair is read against
every forcing whose checked real-name bound is below the same degree.
A lower Woodin can reconstitute weak rows from those fixed signs. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.HODSeat.UBScaleSource
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

structure SteelNameBound (w P μ B U : M.Domain) : Prop where
  words : M.IsCartesianProduct I B w P
  power : M.IsPowerSetOf U B
  size : M.CardinalLessOrEqual I U μ

include C in
theorem steel_cover_from_generics {w P U Q F A B : M.Domain}
    (O : Cond_order_d M P U P) (count : ∃ x : Nat → M.Domain, Function.Surjective x)
    (covers : ∀ {G} (g : Generic_d M P U P G)
      (e : FullMap M (extension_l M Z P U P G)),
      (∀ z, Gval_d M P U P G z (e.map z)) →
        Cr_tree_total_d (preserves_zf_l O Z g)
          (fun i => [e.map w,e.map Q,e.map F,e.map A,e.map B].get i)) :
    Cr_force_cover_d (M:=M) P U w Q F A B := by
  intro p pp pP
  obtain ⟨enum,onto⟩ := count
  let args : Fin 5 → M.Domain := fun i => [w,Q,F,A,B].get i
  obtain ⟨f,chk⟩ := Classical.axiomOfChoice (fun i =>
    (zf_check_l M Z pp (args i)).imp fun _ h => h.1)
  refine ⟨f,chk,forces_countable_l O Z enum onto cr_tree_total_m cr_tree_total_m_freeClosed
    ⟨f,fun _ => p⟩ (fun i => check_name_l M (check_range_l M Z) pp (chk i)) pp pP ?_⟩
  intro G g gp ρ val
  let ZE := preserves_zf_l O Z g
  obtain ⟨e,ck,ef,ei⟩ := check_map_l O Z g gp
  let em : FullMap M (extension_l M Z P U P G) := ⟨e,ei,ef⟩
  have ground a := (gval_check_map_l O Z g gp e ck a (e a)).mpr rfl
  have same i : ρ.bound i = e (args i) := qval_unique_l (val i) (ck _ _ (chk i))
  have eq : ρ.bound = fun i => [e w,e Q,e F,e A,e B].get i :=
    funext (Fin.cases (same 0) (Fin.cases (same 1) (Fin.cases (same 2)
      (Fin.cases (same 3) (Fin.cases (same 4) (fun i => i.elim0))))))
  exact (cr_tree_total_sat_l ZE ρ).mpr (eq.symm ▸ covers g em ground)

include C in
set_option maxHeartbeats 2500000 in
theorem steel_weak_uniform_named_pair {w κ X Q F T U W τ : M.Domain}
    (hw : M.IsOmega w) (oκ : M.IsOrdinal κ) (wκ : M.mem w κ) (τκ : M.mem τ κ)
    (pow : M.IsPowerSetOf W w) (size : M.CardinalLessOrEqual I W τ)
    (src : SteelWeakRows C w κ X Q F T U)
    (count : ∃ x : Nat → M.Domain, Function.Surjective x) :
    ∃ Γ Q₀ F₀ A B, (∃ a, M.mem a Γ) ∧
      (∀ {P V μ L Pwr} (_O : Cond_order_d M P V P), M.mem μ κ →
        SteelNameBound C w P μ L Pwr → SteelNamedPair C w P V Γ Q₀ F₀ A B) ∧
      ∀ {N : Structure.{u}} (ZN : N.Models ZF) (e : FullMap M N), ∀ x,
        (Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) (e.map w) (e.map w) (e.map Q₀) (e.map F₀) (e.map A) x ↔
          Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) x) := by
  obtain ⟨Λ,Y,H,S,pair,hs,tt,negative,force⟩ := rq_bounded_complement_l C
    hw src.pair src.words src.tree src.small pow size oκ wκ τκ src.pool src.exactness
  obtain ⟨Γ,Q₀,F₀,A,B,qp,fs,atree,btree,ne,joined⟩ :=
    steel_old_pair_join C hw src.pair src.words src.tree pair hs tt
  refine ⟨Γ,Q₀,F₀,A,B,ne,?_,fun ZN e x => (joined ZN e x).1⟩
  intro P V μ L Pwr O μκ budget
  refine ⟨qp,fs,atree,btree,fun x fx =>
    ((joined Z (FullMap.identity M) x).2).trans
      ((negative x fx).trans (not_congr ((joined Z (FullMap.identity M) x).1).symm)),?_⟩
  apply steel_cover_from_generics C O count
  intro G g e ground x fx
  let ZE := preserves_zf_l O Z g
  obtain ⟨p,gp⟩ := g.inhabited
  obtain ⟨j,ck,_,_⟩ := check_map_l O Z g gp
  have equal : j = e.map := funext fun a => (gval_check_map_l O Z g gp j ck a (e.map a)).mp (ground a)
  subst j
  obtain ⟨_,_,all⟩ := force O g e.map gp e.inj e.full ck μκ budget.words budget.power budget.size
  by_cases pos : Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) x
  · exact .inl ((joined ZE e x).1.mpr pos)
  · exact .inr ((joined ZE e x).2.mpr ((all x fx).2.mpr pos))

include C in
theorem SteelNamedPair.swap {w P U Γ Q F T S : M.Domain} (count : ∃ x : Nat → M.Domain, Function.Surjective x)
    (O : Cond_order_d M P U P) (t : SteelNamedPair C w P U Γ Q F T S) :
    SteelNamedPair C w P U Γ Q F S T := by
  refine ⟨t.pair,t.words,t.neg,t.pos,?_,?_⟩
  · intro x fx
    exact ⟨fun p n => ((t.signed x fx).mp n) p, fun h =>
      Classical.byContradiction fun pt => h ((t.signed x fx).mpr pt)⟩
  · apply steel_cover_from_generics C O count
    intro G g e ground x fx
    exact (t.cover.truth_l C O g e.map ground x fx).symm

include C in
theorem steel_weak_recover_named_pair_at {w η δ V P U Γ Q F T S : M.Domain}
    (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V)
    (car : Ct_carrier_d I w V P)
    (ord : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (count : ∃ x : Nat → M.Domain, Function.Surjective x) (ηδ : M.mem η δ)
    (ne : ∃ a, M.mem a Γ) (named : SteelNamedPair C w P U Γ Q F T S) :
    ∃ κ Q' F' A U', M.mem η κ ∧ M.mem κ δ ∧ SteelWeakRows C w κ κ Q' F' A U' ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d I w w Q' F' A x ↔ Tp_projection_d I w w Q F T x) := by
  have sep : Separated Z w Q F T S := fun x fx pos neg => ((named.signed x fx).mp neg) pos
  obtain ⟨Q₀,F₀,A,B,qp,fs,aTree,_,sep₀,cov,eq⟩ := steel_prune_countable_tower_cover C hw wd rank car ord
    named.pair named.words named.pos named.neg ne sep named.cover count
  have h := (woodin_weak_pair_of_tower_cover C wd hw ηδ qp fs sep₀ rank car ord cov).1
  obtain ⟨_,_,_,_,reg,_,_⟩ := wd
  obtain ⟨κ,Q',F',A',U',ηκ,κδ,rep,read⟩ := steel_weak_rows_from_data C hw reg.isCardinal.1 qp fs aTree h
  exact ⟨κ,Q',F',A',U',ηκ,κδ,rep,fun x fx => (read x fx).trans (eq x fx).1⟩

#print axioms steel_weak_uniform_named_pair
#print axioms steel_weak_recover_named_pair_at
end UltimateL.Intro.WeakCollapse.ReflectingMeasures

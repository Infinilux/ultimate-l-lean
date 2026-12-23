import UltimateL_WoodinGHBatchWords

/-! A single OD family of maps on the finite sections of the join. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {ω P Q B e N κ I C F p l A a i y t n U : M.Domain}
  (wk : M.mem ω κ) (pair : M.IsCartesianProduct J Q ω P)
  (inj : M.IsSetInjectionFromTo J e Q B) (schedule : GhSchedule (M := M) ω N)
  (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)
  (alpha : GhAlphabet Z ω P κ F p)
variable {D L E s f X : M.Domain} (hw : M.IsOmega ω)
  (reg : M.IsRegularCardinal J κ) (weak : GhWeakPartition Z ω κ)
  (ord : M.IsOrdinal B) (bk : M.mem B κ)
  (sources : ∀ s X, Rd_entry_d s X L ↔ M.mem s I ∧ GhSourceOf (M := M) ω B D U κ s X)

set_predicate GhBatchMap / ghBatchMap_m (ω P Q e N B D U κ F p s f) in M using Z, Z.1 :=
  ⟪∃ n ∈ ω, Fn0_d(n,ω,s) ∧ ∃ A R X, GhStage(ω,B,D,U,κ,n,s,A,R,X) ∧
    GhBatch(ω,P,Q,e,N,κ,F,p,n,A,X,f)⟫

theorem gh_batch_eq {R g : M.Domain} (stage : GhStage (M := M) ω B D U κ n s A R X)
    (sf : Fn0_d n ω s) (map : GhBatchMap Z ω P Q e N B D U κ F p s f)
    (enc : GhBatch Z ω P Q e N κ F p n A X g) : f = g := by
  obtain ⟨m,_,sm,B',S,V,h,k⟩ := map
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sm).2.1
  obtain ⟨rfl,rfl,rfl⟩ := gh_stage_unique Z stage h
  exact Z.1.eq_of_same_members f g fun d => (k d).trans (enc d).symm

include wk pair inj schedule index tab alpha hw reg ord in
set_option maxHeartbeats 550000 in
theorem gh_batch_maps (oi : Od_d I) (oP : Od_d P) (oQ : Od_d Q) (oe : Od_d e) (on' : Od_d N)
    (od : Od_d D) (ou : Od_d U) (of' : Od_d F) (op : M.IsOrdinal p) :
    ∃ Y E, Fn0_d I Y E ∧ Od_d E ∧
      ∀ s f, Rd_entry_d s f E ↔ M.mem s I ∧ GhBatchMap Z ω P Q e N B D U κ F p s f := by
  let φ : BinarySchema 11 := ⟨closedₛ ghBatchMap_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
    (.bound 12) (.bound 1) .newest⟩
  let ρ : Env M 11 := ⟨fun i => [ω,P,Q,e,N,B,D,U,κ,F,p].get i,fun _ => ω⟩
  have sat s f : φ.denote ρ s f ↔ GhBatchMap Z ω P Q e N B D U κ F p s f := by
    simp only [φ,schema_read,ghBatchMap_sat_l Z]
    rfl
  refine gh_table Z φ hw ρ _ sat oi (Fin.cases (od_ordinal_l Z (hw.isOrdinal K))
    (Fin.cases oP (Fin.cases oQ (Fin.cases oe (Fin.cases on' (Fin.cases (od_ordinal_l Z ord)
    (Fin.cases od (Fin.cases ou (Fin.cases (od_ordinal_l Z reg.isCardinal.1)
    (Fin.cases of' (Fin.cases (od_ordinal_l Z op) (fun i => i.elim0)))))))))))) ?_ ?_
  · intro s si
    obtain ⟨n,nw,sf⟩ := (index s).mp si
    have sub := (hw.isOrdinal K).transitive.memberSubset nw
    obtain ⟨A,R,X,h⟩ := gh_stage Z hw B D U κ s sub
    obtain ⟨Y,ys⟩ := ZF.exists_functionSpace Z J n p
    obtain ⟨f,_,enc⟩ := gh_batch Z wk pair inj schedule index tab alpha sub h.2.2 ((rq_words_l Z).mpr ys)
    exact ⟨f,n,nw,fn0_of_function_l K sf,A,R,X,h,enc⟩
  · rintro s _ f g m ⟨_,_,sf,_,_,_,h,enc⟩
    exact gh_batch_eq Z h sf m enc

variable (maps : ∀ s f, Rd_entry_d s f E ↔ M.mem s I ∧ GhBatchMap Z ω P Q e N B D U κ F p s f)

include wk pair inj schedule index tab alpha hw reg weak ord bk sources maps in
theorem gh_batch_assignments {Y V : M.Domain} (lf : Fn0_d I Y L) (ef : Fn0_d I V E) :
    GhAssignments Z ω κ p I L E := by
  have row s X (sx : Rd_entry_d s X L) :
      (∀ Y, Oc_club_d κ Y → ∃ a, M.mem a X ∧ GhInside a Y) ∧ GhPartition (M := M) κ X := by
    obtain ⟨_,n,nw,_,A,R,car,kb,xs⟩ := (sources s X).mp sx
    obtain ⟨ν,vk,small⟩ := gh_carrier_small Z hw ((hw.isOrdinal K).transitive n nw) car
      reg.isCardinal.1 wk bk
    have order := gh_carrier_finite_order Z hw ord car nw kb
    exact ⟨gh_small_correct_rich Z hw wk reg vk small order xs,
      gh_weak_all_colors Z hw wk reg weak vk small order xs⟩
  refine ⟨index,⟨Y,lf⟩,⟨V,ef⟩,?_,fun s X sx => (row s X sx).1,fun s X sx => (row s X sx).2⟩
  intro s n X f Y nw sf sx st ys
  obtain ⟨_,m,_,sm,A,R,h⟩ := (sources s X).mp sx
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sm).2.1
  obtain ⟨g,gf,enc⟩ := gh_batch Z wk pair inj schedule index tab alpha
    ((hw.isOrdinal K).transitive n nw) h.2.2 ys
  exact (gh_batch_eq Z h sf ((maps s f).mp st).2 enc).symm ▸ gf

#print axioms gh_batch_eq
#print axioms gh_batch_maps
#print axioms gh_batch_assignments
end UltimateL.Intro.RankMarker

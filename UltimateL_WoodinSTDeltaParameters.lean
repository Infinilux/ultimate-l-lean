import UltimateL_WoodinSTLiteralParameters
import UltimateL_WoodinGHNativeDeltaTest

/-! Use one SCS quotient of a transitive set containing H.  The same
names work for every bounded test, including real inputs, ordinal
outputs, and countable enumerations which are not themselves reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


noncomputable def ghSTPinEnv {n : Nat} (H S w : M.Domain) (row : Fin n → M.Domain) :
    Env M (n + 3) :=
  ⟨Fin.cases H (Fin.cases S (Fin.cases w row)),fun _ => w⟩

variable {w R θ f g U H S P F Y : M.Domain}
   (real : Baire_d J w R) (idx : Kc_index_d J w f g)
   (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
   (un : GhSCSUniverse Z w R f g U)

structure GhSTAtlas (w R θ H Y P F : M.Domain) (π : M.Domain → M.Domain) : Prop where
  map : Wc_map_d R P Y F
  hull : M.mem H Y
  edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v)
  edges : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P)
  rows : GhBinaryTest Z w R θ (GhRealRow Z w R P)
  read : ∀ a, M.mem a R → Rd_entry_d a (π a) F

include real idx ad dc th un in
theorem gh_st_atlas (hu : M.mem H U) :
    ∃ Y P F π, GhSTAtlas Z w R θ H Y P F π := by
  obtain ⟨Y,hy,P,F,_,B,wf,_,sus,edge,rd,_⟩ := (gh_parameter_union_iff Z real idx un H).mp hu
  have pres := (gh_martin_two_suslin Z real ad dc th sus).1
  have one (a : M.Domain) : ∃ b, M.mem a R → Rd_entry_d a b F := by
    by_cases ar : M.mem a R
    · obtain ⟨b,_,ab⟩ := wf.function.2.1 _ ar
      exact ⟨b,fun _ => ab⟩
    exact ⟨a,fun h => (ar h).elim⟩
  let π a := Classical.choose (one a)
  have read (a : M.Domain) (ar : M.mem a R) : Rd_entry_d a (π a) F :=
    Classical.choose_spec (one a) ar
  exact ⟨Y,P,F,π,wf,hy,edge,gh_presented_edges_pc Z real ad dc th pres rd,
    gh_st_row_test Z real idx ad dc th rd sus.1 pres,read⟩

include real ad dc th in
set_option maxHeartbeats 2000000 in
theorem gh_st_delta_parameters {π : M.Domain → M.Domain} (atls : GhSTAtlas Z w R θ H Y P F π)
    (sh : M.mem S H) (wh : M.mem w H)
    {n : Nat} (φ : Formula 1 (n+3)) (cl : φ.FreeClosed) (del : φ.IsDelta0)
    (v : M.Domain → Fin n → M.Domain) (names : GhVariables (M:=M) w v) :
    GhPointclass Z w R θ (fun z =>
      Formula.satisfies (ghSTPinEnv (M:=M) H S w (fun i => π (v z i))) φ) := by
  obtain ⟨wf,hy,edge,ep,_,read⟩ := atls
  obtain ⟨h,hr,hh⟩ := wf.onto H hy
  obtain ⟨s,sr,ss⟩ := wf.onto S (wf.transitive _ hy _ sh)
  obtain ⟨m,mr,mm⟩ := wf.onto w (wf.transitive _ hy _ wh)
  let body (z h' s' m' : M.Domain) := Formula.satisfies
    (ghSTPinEnv (M:=M) (π h') (π s') (π m') (fun i => π (v z i))) φ
  have pc : GhPointclass Z w R θ (fun z => body z h s m) := by
    apply gh_pc_pin_three Z real ad dc th hr sr mr body
    intro t h' s' m' nt nh ns nm
    exact gh_exact_diagram_delta Z real ad dc th wf edge @ep π read del cl
      (fun z => Fin.cases (motive:=fun _ => M.Domain) (h' z) (Fin.cases (motive:=fun _ => M.Domain) (s' z) (Fin.cases (motive:=fun _ => M.Domain) (m' z) (v (t z)))))
      (Fin.cases nh (Fin.cases ns (Fin.cases nm (fun i => gh_real_comp Z real (names i) nt))))
      (fun z => ghSTPinEnv (M:=M) (π (h' z)) (π (s' z)) (π (m' z)) (fun i => π (v (t z) i)))
      (fun _ _ => Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
  apply gh_pc_congr Z pc
  intro z _
  dsimp only [body]
  rw [(fn0_function_l K wf.function).1.2 _ _ _ (read _ hr) hh,
      (fn0_function_l K wf.function).1.2 _ _ _ (read _ sr) ss,
      (fn0_function_l K wf.function).1.2 _ _ _ (read _ mr) mm]

#print axioms gh_st_atlas
#print axioms gh_st_delta_parameters
end UltimateL.Intro.RankMarker

import UltimateL_WoodinGHNormNamedCertifiedCore
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhNormMainLane (w R f g H L : M.Domain) : Prop :=
  M.MemberSubset L R ∧ ∀ u, M.mem u R → (M.mem u L ↔ ∃ c, M.mem c H ∧ GhCodePair w f g u f c)

include Z in
theorem gh_norm_main_lane_exists (w R f g H : M.Domain) :
    ∃ L, GhNormMainLane (M:=M) w R f g H L ∧
      ∀ L', GhNormMainLane (M:=M) w R f g H L' → L'=L := by
  obtainₛ L,p := ⟪u ∈ R | ∃ c ∈ H, GhCodePair(w,f,g,u,f,c)⟫
  have m : GhNormMainLane (M:=M) w R f g H L :=
    ⟨fun u ul=>((p u).mp ul).1,fun u ur=>(p u).trans (and_iff_right ur)⟩
  exact ⟨L,m,fun L' m'=>Z.1.eq_of_same_members _ _ fun u => by
    by_cases h : M.mem u R
    · exact (m'.2 u h).trans (m.2 u h).symm
    · exact iff_of_false (fun e=>h (m'.1 u e)) (fun e=>h (m.1 u e))⟩

private noncomputable def oracleLaneRead : Rt_form_m 3 :=
  kc_rt_rename_m gh_real_edge_t (fun i=>[0,1,1,2].get i)

/-- Lift any real formula interpreted over L to the main oracle H without
adding either L or H as a free real. Params p,q select the original f,g. -/
noncomputable def ghNormMainLaneAt {a m} (φ : Rt_form_m a) (ns : Fin a → Fin m)
    (p q : Fin m) : Rt_form_m m := gh_rt_decode_m oracleLaneRead φ ns (fun i=>[p,q].get i)

theorem gh_norm_main_lane_at {a m} {w R H L f g : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (hr : M.MemberSubset H R)
    (lane : GhNormMainLane (M:=M) w R f g H L)
    (φ : Rt_form_m a) (ns : Fin a → Fin m) (p q : Fin m) (s : Fin m → M.Domain)
    (hp : s p=f) (hq : s q=g) (rs : ∀ i, M.mem (s (ns i)) R) :
    Rt_truth_d H R (ghNormMainLaneAt φ ns p q) s ↔ Rt_truth_d L R φ (s ∘ ns) := by
  apply gh_rt_decode_truth
  · intro u ur
    let sel : Fin 2 → Fin m := fun i=>[p,q].get i
    let dup : Fin 4 → Fin 3 := fun i=>[0,1,1,2].get i
    have eq : (Fin.cases u (s ∘ sel) : Fin 3 → M.Domain) ∘ dup = fun i=>[u,f,f,g].get i :=
      funext (Fin.cases rfl (Fin.cases hp (Fin.cases hp (Fin.cases hq (fun j=>j.elim0)))))
    exact (lane.2 u ur).trans <| ((exists_congr fun _ => and_comm).trans
      ((gh_real_edge_truth Z real idx.fst hr).symm.trans ((Iff.of_eq
        (congrArg (Rt_truth_d H R gh_real_edge_t) eq)).symm.trans
          (kc_rt_rename_truth_l gh_real_edge_t dup H R (Fin.cases u (s ∘ sel))).symm)))
  · exact rs

/-- nb,nD,f,g. There is exactly one marked packed pair, the literal
pair of these two names. The frontier ordinal and its actual stage are
named in the oracle, not supplied to the final row formula. -/
noncomputable def ghNormNamesTag : Rt_form_m 4 :=
  .forallR (ghNormIff (kc_rt_rename_m gh_real_edge_t (fun i=>[0,4,3,4].get i))
    (kc_rt_rename_m ghTablePair (fun i=>[1,2,3,4,0].get i)))

theorem gh_norm_names_tag {w R H f g a b : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (hr : M.MemberSubset H R)
    (ar : M.mem a R) (br : M.mem b R) :
    Rt_truth_d H R ghNormNamesTag (fun i=>[a,b,f,g].get i) ↔
      ∃ m, M.mem m R ∧ GhCodePair w f g a b m ∧
      ∀ u, M.mem u R → (u=m ↔ ∃ c, M.mem c H ∧ GhCodePair w f g u g c) := by
  let v : Fin 4 → M.Domain := fun i=>[a,b,f,g].get i
  have atU u (ur : M.mem u R) :
      Rt_truth_d H R (ghNormIff (kc_rt_rename_m gh_real_edge_t (fun i=>[0,4,3,4].get i))
        (kc_rt_rename_m ghTablePair (fun i=>[1,2,3,4,0].get i))) (Fin.cases u v) ↔
        ((∃ c, M.mem c H ∧ GhCodePair w f g u g c) ↔ GhCodePair w f g a b u) := by
    let i₁ : Fin 4 → Fin 5 := fun i=>[0,4,3,4].get i
    let i₂ : Fin 5 → Fin 5 := fun i=>[1,2,3,4,0].get i
    have e₁ : (Fin.cases u v : Fin 5 → M.Domain) ∘ i₁ = fun i=>[u,g,f,g].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0)))))
    have e₂ : (Fin.cases u v : Fin 5 → M.Domain) ∘ i₂ = fun i=>[a,b,f,g,u].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0))))))
    refine (gh_norm_iff ..).trans (iff_congr ?_ ?_)
    · rw [kc_rt_rename_truth_l,e₁]
      exact (gh_real_edge_truth (x:=u) (y:=g) (g:=g) Z real idx.fst hr).trans (exists_congr fun _ => and_comm)
    · rw [kc_rt_rename_truth_l,e₂]
      exact gh_table_pair Z real idx ar br ur
  have rf a (h : M.mem a R) := fn0_of_function_l K ((real.2 a).mp h)
  constructor
  · intro ok
    obtain ⟨m,mp⟩ := gh_codePair_exists Z real.1 idx (rf a ar) (rf b br)
    refine ⟨m,(real.2 m).mpr (fn0_function_l K mp.1),mp,fun u ur => ?_⟩
    have read := ((atU u ur).mp (ok u ur)).symm
    exact (show u=m ↔ GhCodePair w f g a b u from ⟨fun h=>h ▸ mp,fun p=>gh_pair_unique Z idx (rf a ar) (rf b br) p mp⟩).trans read
  · rintro ⟨m,_,mp,mk⟩ u ur
    apply (atU u ur).mpr
    exact (mk u ur).symm.trans ⟨fun h=>h ▸ mp,fun p=>gh_pair_unique Z idx (rf a ar) (rf b br) p mp⟩

#print axioms gh_norm_main_lane_at
#print axioms gh_norm_names_tag
end UltimateL.Intro.RankMarker
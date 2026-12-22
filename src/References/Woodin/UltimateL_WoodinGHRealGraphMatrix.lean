import UltimateL_WoodinGHRealRawTruth
import UltimateL_WoodinGHRealNoChain

/-! Assemble the actual low-basis formula. Except for one local predicate
for matching a literal real to a raw name, all graph tests are now
compiled over the actual reals with one free predicate E. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Relative Internal Descriptive Pmax
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
variable {ω R f g x E P : M.Domain}
    (real : Baire_d J ω R) (idx : Kc_index_d J ω f g)
    (sub : M.MemberSubset E R)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair ω f g a b c ∧ M.mem c E)

private def ghCongrRaw_m : Formula 1 0 :=
  .forallE (.forallE (.forallE
    (.imp (Formula.extensionalEq (.bound 2) (.bound 1))
      (.imp (.mem (.bound 2) .newest) (.mem (.bound 1) .newest)))))

private theorem ghCongrRaw_closed : ghCongrRaw_m.FreeClosed :=
  ⟨Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)),⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

private noncomputable def ghCongrReal_t : Rt_form_m 2 :=
  gh_real_raw_t ghCongrRaw_m ghCongrRaw_closed 0 1 Fin.elim0

include real idx sub read in
private theorem gh_congr_real_truth (hne : ∃ a, M.mem a R) :
    Rt_truth_d E R ghCongrReal_t (fun i => [f,g].get i) ↔
      ∀ a b, M.mem a R → M.mem b R → GhPredEq R P a b →
        ∀ u, M.mem u R → Rd_entry_d a u P → Rd_entry_d b u P := by
  let N := smdl_structure_l J (R := P) hne
  have hn := hne
  obtain ⟨a,ar⟩ := hn
  let ρ : Env N 0 := ⟨Fin.elim0,fun _ => ⟨a,ar⟩⟩
  have rr := gh_real_raw_truth Z real idx sub read hne ghCongrRaw_m ghCongrRaw_closed
    0 1 Fin.elim0 (fun i => [f,g].get i) rfl rfl ρ (fun i => i.elim0)
  refine rr.trans ?_
  simp only [ghCongrRaw_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_extensionalEq_iff]
  constructor
  · intro h a b ar br ab u ur au
    have eq : N.SameMembers ⟨a,ar⟩ ⟨b,br⟩ := fun z => ab z.val z.property
    exact h ⟨a,ar⟩ ⟨b,br⟩ ⟨u,ur⟩ eq au
  · intro h a b u eq au
    exact h a.val b.val a.property b.property (fun z zr => eq ⟨z,zr⟩) u.val u.property au

/-- Three parameter slots are x,f,g. A supplied *real formula* for the
row predicate uses slots a,y,f,g; its real parameters remain fixed when
the basis theorem changes the candidate set E. -/
noncomputable def gh_real_graph_test_t (row : Rt_form_m 4)
    (φ : Formula 1 2) (cl : φ.FreeClosed) : Rt_form_m 3 :=
  .conj (kc_rt_rename_m gh_real_no_chain_t (fun j => [1,2].get j)) (.conj
    (kc_rt_rename_m ghCongrReal_t (fun j => [1,2].get j)) (.conj
      (.forallR (.existsR (kc_rt_rename_m row (fun j => [0,1,3,4].get j))))
      (.existsR (.conj (kc_rt_rename_m row (fun j => [0,1,2,3].get j))
        (kc_rt_rename_m (gh_real_seed_od_t φ cl) (fun j => [0,2,3].get j))))))

set_option maxHeartbeats 950000 in
include real idx sub read in
theorem gh_real_graph_test_truth {row : Rt_form_m 4}
    (rowRead : ∀ a y, M.mem a R → M.mem y R →
      (Rt_truth_d E R row (fun j => [a,y,f,g].get j) ↔ GhRealRow Z ω R P a y))
    (xr : M.mem x R) {φ : Formula 1 2} (cl : φ.FreeClosed) :
    Rt_truth_d E R (gh_real_graph_test_t row φ cl) (fun j => [x,f,g].get j) ↔
      GhGraphTest Z ω R f g x E P φ := by
  let v : Fin 3 → M.Domain := fun j => [x,f,g].get j
  have hne : ∃ a, M.mem a R := ⟨x,xr⟩
  have tr₀ (ψ : Rt_form_m 2) :
      Rt_truth_d E R (kc_rt_rename_m ψ (fun j => [1,2].get j)) v ↔
        Rt_truth_d E R ψ (fun j => [f,g].get j) := by
    have eq : v ∘ (fun j : Fin 2 => [1,2].get j) = fun j => [f,g].get j :=
      funext (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))
    rw [kc_rt_rename_truth_l,eq]
    rfl
  have tr₁ a y (ar : M.mem a R) (yr : M.mem y R) :
      Rt_truth_d E R (kc_rt_rename_m row (fun j => [0,1,3,4].get j))
        (Fin.cases a (Fin.cases y v)) ↔ GhRealRow Z ω R P a y := by
    have eq : (Fin.cases a (Fin.cases y v) : Fin 5 → M.Domain) ∘
        (fun j : Fin 4 => [0,1,3,4].get j) = fun j => [a,y,f,g].get j :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))))
    rw [kc_rt_rename_truth_l,eq]
    exact rowRead a y ar yr
  have tr₂ a (ar : M.mem a R) :
      Rt_truth_d E R (kc_rt_rename_m row (fun j => [0,1,2,3].get j)) (Fin.cases a v) ↔
        GhRealRow Z ω R P a x := by
    have eq : (Fin.cases a v : Fin 4 → M.Domain) ∘ (fun j : Fin 4 => [0,1,2,3].get j) =
        fun j => [a,x,f,g].get j :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))))
    rw [kc_rt_rename_truth_l,eq]
    exact rowRead a x ar xr
  have tr₃ (h : ∃ a, M.mem a R) (a : (smdl_structure_l J (R := P) h).Domain) :
      Rt_truth_d E R (kc_rt_rename_m (gh_real_seed_od_t φ cl) (fun j => [0,2,3].get j))
        (Fin.cases a.val v) ↔
        Formula.satisfies (⟨fun _ => a,fun _ => a⟩) (ghSomeSeed_m (.newest : Term 1)) ∧
        Formula.satisfies (⟨fun _ => a,fun _ => a⟩) (gh_raw_od_m φ) := by
    have eq : (Fin.cases a.val v : Fin 4 → M.Domain) ∘ (fun j : Fin 3 => [0,2,3].get j) =
        fun j => [a.val,f,g].get j :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0))))
    rw [kc_rt_rename_truth_l,eq]
    exact gh_real_seed_od_truth Z real idx sub read h a φ cl
  change Rt_truth_d E R (gh_real_graph_test_t row φ cl) v ↔ _
  simp only [gh_real_graph_test_t,Rt_truth_d,tr₀]
  constructor
  · rintro ⟨nc,cg,cover,a,ar,ax,hd⟩
    refine ⟨sub,read,(gh_real_no_chain_truth Z real idx sub read).mp nc,
      (gh_congr_real_truth Z real idx sub read hne).mp cg,?_,hne,⟨a,ar⟩,
      (tr₂ a ar).mp ax,(tr₃ hne ⟨a,ar⟩).mp hd⟩
    intro y yr
    obtain ⟨b,br,t⟩ := cover y yr
    exact ⟨b,br,(tr₁ b y br yr).mp t⟩
  · rintro ⟨_,_,nc,cg,cover,h,a,ax,hd⟩
    refine ⟨(gh_real_no_chain_truth Z real idx sub read).mpr nc,
      (gh_congr_real_truth Z real idx sub read hne).mpr cg,?_,a.val,a.property,
      (tr₂ a.val a.property).mpr ax,(tr₃ h a).mpr hd⟩
    intro y yr
    obtain ⟨b,br,t⟩ := cover y yr
    exact ⟨b,br,(tr₁ b y br yr).mpr t⟩

#print axioms gh_real_graph_test_truth
end UltimateL.Intro.RankMarker

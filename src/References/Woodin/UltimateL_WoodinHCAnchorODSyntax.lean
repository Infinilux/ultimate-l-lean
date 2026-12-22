import UltimateL_WoodinHCAnchorSyntax

/-! Choose the real's raw name and its well-formed chart in the same
HC existential query as the raw ordinal-definition sentence. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

noncomputable def hc_anchor_ord_at_m (φ : Formula 1 2) (cl : φ.FreeClosed) : Kh_form_m 5 :=
  .existsE (.conj
    (kh_rename_m hc_name_guard (fun k => [0,1,2,3].get k))
    (.conj
      (kh_rename_m (.conj hc_anchor_atoms_m hc_anchor_exhaust_m)
        (fun k => [1,2,3,4,0].get k))
      (.existsE (.conj (kh_rename_m hc_packed_row_m (fun k => [2,3,4,1,6,0].get k))
        (hc_raw_formula hc_name_guard hc_name_edge (gh_raw_od_m φ) (gh_raw_od_closed φ cl)
          (fun i => [2,3,4].get i) (fun _ => 0))))))

private theorem hc_anchor_chart_truth_from_array (p : GhNameQueryData Z)
    {T H c C : M.Domain} (hH : p.HC H) (cH : p.HC c)
    (hF : M.IsSetFunctionFromTo I H p.ω T) (hO : M.IsSetSurjectiveOnto I H p.ω T)
    (cf : M.IsSetFunctionFromTo I C p.ω p.R)
    (read : ∀ i a, Rd_entry_d i a C ↔ M.mem i p.ω ∧ GhPackedRow p.ω p.f p.g c i a) :
    (Kh_truth_d p.E p.HC hc_anchor_atoms_m (fun i => [p.ω,p.f,p.g,H,c].get i) ∧
      Kh_truth_d p.E p.HC hc_anchor_exhaust_m (fun i => [p.ω,p.f,p.g,H,c].get i)) ↔
        GhCountedChart Z p.ω p.R p.P T H C := by
  rw [hc_anchor_atoms_read Z p hH cH, hc_anchor_exhaust_read Z (H := H) p cH]
  constructor
  · rintro ⟨atoms,exhaust⟩
    refine ⟨hF,hO,cf,?_,?_⟩
    · intro i j a b s t is jt ia jb
      obtain ⟨iw,ra⟩ := (read i a).mp ia
      obtain ⟨jw,rb⟩ := (read j b).mp jb
      exact atoms i j s t a b iw jw is jt ra rb
    · intro i a b ia bR ba
      obtain ⟨iw,ra⟩ := (read i a).mp ia
      obtain ⟨j,d,jw,row,eq⟩ := exhaust i a b iw ra bR ba
      exact ⟨j,d,(read j d).mpr ⟨jw,row⟩,eq⟩
  · intro m
    constructor
    · intro i j s t a b iw jw is jt ra rb
      exact m.atoms i j a b s t is jt ((read i a).mpr ⟨iw,ra⟩) ((read j b).mpr ⟨jw,rb⟩)
    · intro i a b iw ra bR ba
      obtain ⟨j,d,jd,eq⟩ := m.exhaust i a b ((read i a).mpr ⟨iw,ra⟩) bR ba
      obtain ⟨jw,row⟩ := (read j d).mp jd
      exact ⟨j,d,jw,row,eq⟩

set_option maxHeartbeats 300000 in
theorem hc_anchor_ord_at_truth (p : GhNameQueryData Z) {T H i : M.Domain}
    (iw : M.mem i p.ω) (hH : p.HC H)
    (hF : M.IsSetFunctionFromTo I H p.ω T) (hO : M.IsSetSurjectiveOnto I H p.ω T)
    (idx : Kc_index_d I p.ω p.f p.g) (φ : Formula 1 2) (cl : φ.FreeClosed) :
    Kh_truth_d p.E p.HC (hc_anchor_ord_at_m φ cl) (fun k => [p.ω,p.f,p.g,H,i].get k) ↔
      ∃ C, GhCountedChart Z p.ω p.R p.P T H C ∧ ∃ a : p.raw.Domain,
        Rd_entry_d i a.val C ∧ Formula.satisfies
          (⟨fun _ => a,fun _ => a⟩ : Env p.raw 1) (gh_raw_od_m φ) := by
  let v : Fin 5 → M.Domain := fun k => [p.ω,p.f,p.g,H,i].get k
  have iH := p.trans _ p.wH _ iw
  have re (c : M.Domain) (cH : p.HC c) :
      Kh_truth_d p.E p.HC
        (kh_rename_m hc_name_guard (fun k => [0,1,2,3].get k))
        (Fin.cases c v) ↔ M.mem c p.R := by
    have eq : (Fin.cases c v) ∘ (fun k : Fin 4 => [0,1,2,3].get k) =
        (fun k : Fin 4 => [c,p.ω,p.f,p.g].get k) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))))
    have h := kh_rename_truth_l (A := p.E) (P := p.HC) hc_name_guard (fun k => [0,1,2,3].get k) (Fin.cases c v)
    rw [eq] at h
    exact h.trans (hc_name_guard_truth Z p.trans p.real p.wH p.fH p.gH c cH)
  have ro (c a : M.Domain) (cH : p.HC c) (aH : p.HC a) :
      Kh_truth_d p.E p.HC (kh_rename_m hc_packed_row_m (fun k => [2,3,4,1,6,0].get k))
        (Fin.cases a (Fin.cases c v)) ↔ GhPackedRow p.ω p.f p.g c i a := by
    have eq : (Fin.cases a (Fin.cases c v)) ∘ (fun k : Fin 6 => [2,3,4,1,6,0].get k) =
        (fun k : Fin 6 => [p.ω,p.f,p.g,c,i,a].get k) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))))))
    have h := kh_rename_truth_l (A := p.E) (P := p.HC) hc_packed_row_m (fun k => [2,3,4,1,6,0].get k)
      (Fin.cases a (Fin.cases c v))
    rw [eq] at h
    exact h.trans (hc_packed_row_truth Z p cH iH aH)
  have ch (c : M.Domain) :
      Kh_truth_d p.E p.HC (kh_rename_m (.conj hc_anchor_atoms_m hc_anchor_exhaust_m)
        (fun k => [1,2,3,4,0].get k)) (Fin.cases c v) ↔
        Kh_truth_d p.E p.HC hc_anchor_atoms_m (fun k => [p.ω,p.f,p.g,H,c].get k) ∧
        Kh_truth_d p.E p.HC hc_anchor_exhaust_m (fun k => [p.ω,p.f,p.g,H,c].get k) := by
    have eq : (Fin.cases c v) ∘ (fun k : Fin 5 => [1,2,3,4,0].get k) =
        (fun k : Fin 5 => [p.ω,p.f,p.g,H,c].get k) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun k => k.elim0))))))
    have h := kh_rename_truth_l (A := p.E) (P := p.HC) (.conj hc_anchor_atoms_m hc_anchor_exhaust_m)
      (fun k => [1,2,3,4,0].get k) (Fin.cases c v)
    rw [eq] at h
    exact h
  have od (c : M.Domain) (a : p.raw.Domain) :
      Kh_truth_d p.E p.HC
        (hc_raw_formula hc_name_guard hc_name_edge (gh_raw_od_m φ) (gh_raw_od_closed φ cl)
          (fun i => [2,3,4].get i) (fun _ => 0)) (Fin.cases a.val (Fin.cases c v)) ↔
      Formula.satisfies (⟨fun _ => a,fun _ => a⟩ : Env p.raw 1) (gh_raw_od_m φ) :=
    hc_name_query_truth Z p.trans p.real p.cover p.wH p.fH p.gH p.read p.hne
      (gh_raw_od_m φ) (gh_raw_od_closed φ cl) (fun i => [2,3,4].get i) (fun _ => 0)
      (Fin.cases a.val (Fin.cases c v)) (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
      (⟨fun _ => a,fun _ => a⟩ : Env p.raw 1) (fun _ => rfl)
  change (∃ c, p.HC c ∧ Kh_truth_d p.E p.HC
      (kh_rename_m hc_name_guard (fun k => [0,1,2,3].get k)) (Fin.cases c v) ∧
      Kh_truth_d p.E p.HC (kh_rename_m (.conj hc_anchor_atoms_m hc_anchor_exhaust_m)
        (fun k => [1,2,3,4,0].get k)) (Fin.cases c v) ∧
      ∃ a, p.HC a ∧ Kh_truth_d p.E p.HC
        (kh_rename_m hc_packed_row_m (fun k => [2,3,4,1,6,0].get k)) (Fin.cases a (Fin.cases c v)) ∧
        Kh_truth_d p.E p.HC
          (hc_raw_formula hc_name_guard hc_name_edge (gh_raw_od_m φ) (gh_raw_od_closed φ cl)
            (fun i => [2,3,4].get i) (fun _ => 0)) (Fin.cases a (Fin.cases c v))) ↔ _
  constructor
  · rintro ⟨c,cH,cr,chr,a,aH,str,hφ⟩
    have cR := (re c cH).mp cr
    obtain ⟨C,cF,read⟩ := gh_decode_packed_chart Z p.real idx
      (fn0_of_function_l (ZF.modelsKP Z) ((p.real.2 c).mp cR))
    have row := (ro c a cH aH).mp str
    have ia := (read i a).mpr ⟨iw,row⟩
    have aR := cF.output_mem_of_pairMember ia
    exact ⟨C,(hc_anchor_chart_truth_from_array Z p hH cH hF hO cF read).mp ((ch c).mp chr),
      ⟨a,aR⟩,ia,(od c ⟨a,aR⟩).mp hφ⟩
  · rintro ⟨C,chart,a,ia,hφ⟩
    obtain ⟨c,cR,read⟩ := gh_encode_packed_chart Z p.real idx chart.names
    have cH := p.cover _ cR
    have aH := p.cover _ a.property
    exact ⟨c,cH,(re c cH).mpr cR,
      (ch c).mpr ((hc_anchor_chart_truth_from_array Z p hH cH hF hO chart.names read).mpr chart),
      a.val,aH,(ro c a.val cH aH).mpr ((read _ _).mp ia).2,(od c a).mpr hφ⟩

attribute [irreducible] hc_anchor_ord_at_m

#print axioms hc_anchor_ord_at_truth
end UltimateL.Intro.RankMarker

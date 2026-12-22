import UltimateL_WoodinHCAnchorChart

/-! A full omega-indexed chart of raw real names is represented by one
real, not by a function presumed to belong to the HC comparison. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal Pmax
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- The i-th row of c, using the two real index columns. -/
set_predicate GhPackedRow / ghPackedRow_m (ω f g c i a) in M :=
  ⟪Fn0_d(ω,ω,a) ∧ ∀ j ∈ ω, ∀ v ∈ ω, rd_entry0_sat_l(j,v,a) ↔
    ∃ k ∈ ω, rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g) ∧ rd_entry0_sat_l(k,v,c)⟫

theorem ghPackedRow_delta {n} (w f g c i a : Term n) :
    (ghPackedRow_m w f g c i a).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _
    (.iff (rd_entry0_delta_l ..) (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))

private theorem gh_ω_index {ω f g i j : M.Domain} (hw : M.IsOmega ω)
    (idx : Kc_index_d I ω f g) (iw : M.mem i ω) (jw : M.mem j ω) :
    ∃ k, M.mem k ω ∧ Rd_entry_d k i f ∧ Rd_entry_d k j g ∧
      ∀ l, Rd_entry_d l i f → Rd_entry_d l j g → l = k := by
  let o := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨k,code⟩ := oc_pair_exists_l I Z (o.mem iw) (o.mem jw)
  have r := (idx.read k i j).mpr ⟨iw,jw,code⟩
  exact ⟨k,oc_pair_natural_l I Z hw iw jw code,r.1,r.2,
    fun l li lj => oc_pair_unique_l I Z ((idx.read l i j).mp ⟨li,lj⟩).2.2 code⟩

include Z in
theorem gh_packed_row_unique {ω f g c i a b : M.Domain}
    (ha : GhPackedRow ω f g c i a) (hb : GhPackedRow ω f g c i b) :
    a = b := by
  let k := ZF.modelsKP Z
  have sub {a b : M.Domain} (ha : GhPackedRow ω f g c i a)
      (hb : GhPackedRow ω f g c i b) (j v : M.Domain) (jv : Rd_entry_d j v a) :
      Rd_entry_d j v b := by
    have ⟨jw,vw⟩ := ha.1.bound_l jv
    exact (hb.2 j jw v vw).mpr ((ha.2 j jw v vw).mp jv)
  exact (fn0_function_l k ha.1).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l k hb.1).1.1
    (fun j v => ⟨sub ha hb j v,sub hb ha j v⟩)

theorem gh_packed_row_exists {ω f g c i : M.Domain} (hw : M.IsOmega ω)
    (idx : Kc_index_d I ω f g) (cf : Fn0_d ω ω c) (iw : M.mem i ω) :
    ∃ a, GhPackedRow ω f g c i a := by
  let k := ZF.modelsKP Z
  obtainₛ (point) a,aF,read := ⟪j ∈ ω ↦ v ∈ ω | ∃ u ∈ ω,
      rd_entry0_sat_l(u,i,f) ∧ rd_entry0_sat_l(u,j,g) ∧ rd_entry0_sat_l(u,v,c)⟫ using I
  case value =>
    intro j jw
    obtain ⟨u,uw,ui,uj,uniq⟩ := gh_ω_index Z hw idx iw jw
    obtain ⟨v,vw,uv⟩ := cf.2.1 u uw
    refine ⟨v,vw,⟨u,uw,ui,uj,uv⟩,?_⟩
    rintro z ⟨l,_,li,lj,lz⟩
    exact ((fn0_function_l k cf).1.2 u z v (uniq l li lj ▸ lz) uv).symm
  exact ⟨a,fn0_of_function_l k aF,fun j jw v _ =>
    (read j v).trans (and_iff_right jw)⟩

/-- Any real coding an array yields its actual omega-length graph of
rows, even in the smaller model. -/
theorem gh_decode_packed_chart {ω R f g c : M.Domain}
    (real : Baire_d I ω R) (idx : Kc_index_d I ω f g) (cf : Fn0_d ω ω c) :
    ∃ C, M.IsSetFunctionFromTo I C ω R ∧
      ∀ i a, Rd_entry_d i a C ↔ M.mem i ω ∧ GhPackedRow ω f g c i a := by
  let k := ZF.modelsKP Z
  obtainₛ (point) C,cF,read := ⟪i ∈ ω ↦ a ∈ R | a ∈ R ∧ GhPackedRow(ω,f,g,c,i,a)⟫ using I
  case total =>
    intro i iw
    obtain ⟨a,h⟩ := gh_packed_row_exists Z real.1 idx cf iw
    exact ⟨a,(real.2 a).mpr (fn0_function_l k h.1),h⟩
  case unique =>
    intro i iw a b ha hb
    exact gh_packed_row_unique Z ha.2 hb.2
  exact ⟨C,cF,fun i a => (read i a).trans (and_congr_right fun _ =>
    ⟨And.right,fun h => ⟨(real.2 a).mpr (fn0_function_l k h.1),h⟩⟩)⟩

/-- Pack each named chart row into an actual real. This is an omega
array, not a finite sequence constructor with a nonstandard index. -/
theorem gh_encode_packed_chart {ω R f g C : M.Domain}
    (real : Baire_d I ω R) (idx : Kc_index_d I ω f g)
    (chart : M.IsSetFunctionFromTo I C ω R) :
    ∃ c, M.mem c R ∧ ∀ i a, Rd_entry_d i a C ↔
      M.mem i ω ∧ GhPackedRow ω f g c i a := by
  let k := ZF.modelsKP Z
  obtainₛ (point) c,cF,read := ⟪n ∈ ω ↦ v ∈ ω | ∃ i ∈ ω, ∃ j ∈ ω, ∃ a ∈ R,
      rd_entry0_sat_l(n,i,f) ∧ rd_entry0_sat_l(n,j,g) ∧ rd_entry0_sat_l(i,a,C) ∧
        rd_entry0_sat_l(j,v,a)⟫ using I
  case value =>
    intro n nw
    obtain ⟨i,iw,ni⟩ := idx.fst.2.1 n nw
    obtain ⟨j,jw,nj⟩ := idx.snd.2.1 n nw
    obtain ⟨a,aR,ia⟩ := chart.2.2 i iw
    obtain ⟨v,vw,jv⟩ := ((real.2 a).mp aR).2.2 j jw
    refine ⟨v,vw,⟨i,iw,j,jw,a,aR,ni,nj,ia,jv⟩,?_⟩
    rintro u ⟨i',_,j',_,a',_,ni',nj',ia',ju⟩
    have eqI := (fn0_function_l k idx.fst).1.2 n i' i ni' ni
    subst i'
    have eqJ := (fn0_function_l k idx.snd).1.2 n j' j nj' nj
    subst j'
    have eqA := chart.1.2 i a' a ia' ia
    subst a'
    exact (((real.2 a).mp aR).1.2 j u v ju jv).symm
  have row (i a : M.Domain) (ia : Rd_entry_d i a C) : GhPackedRow ω f g c i a := by
    have aw := fn0_of_function_l k ((real.2 a).mp (chart.output_mem_of_pairMember ia))
    refine ⟨aw,?_⟩
    intro j jw v vw
    constructor
    · intro jv
      obtain ⟨n,nw,ni,nj,_⟩ := gh_ω_index Z real.1 idx (chart.input_mem_of_pairMember ia) jw
      exact ⟨n,nw,ni,nj,(read n v).mpr
        ⟨nw,i,chart.input_mem_of_pairMember ia,j,jw,a,chart.output_mem_of_pairMember ia,ni,nj,ia,jv⟩⟩
    · rintro ⟨n,_,ni,nj,nv⟩
      obtain ⟨_,i',_,j',_,a',_,ni',nj',ia',j'v⟩ := (read n v).mp nv
      have eqI := (fn0_function_l k idx.fst).1.2 n i' i ni' ni
      subst i'
      have eqJ := (fn0_function_l k idx.snd).1.2 n j' j nj' nj
      subst j'
      exact (chart.1.2 i a' a ia' ia) ▸ j'v
  refine ⟨c,(real.2 c).mpr cF,fun i a => ⟨fun ia => ⟨chart.input_mem_of_pairMember ia,row i a ia⟩,?_⟩⟩
  rintro ⟨iw,aRow⟩
  obtain ⟨b,bR,ib⟩ := chart.2.2 i iw
  exact gh_packed_row_unique Z (row i b ib) aRow ▸ ib

/-- Read extensional equality of raw names in HC, using the full
real-name domain rather than equality of the Baire labels. -/
noncomputable def hc_name_same : Kh_form_m 5 :=
  hc_raw_formula hc_name_guard hc_name_edge
    (Formula.extensionalEq (.bound 0) (.bound 1))
    (by decide)
    (fun i => i.succ.succ) (fun i => i.castAdd 3)

theorem hc_name_same_truth (p : GhNameQueryData Z)
    {a b : M.Domain} (aR : M.mem a p.R) (bR : M.mem b p.R) :
    Kh_truth_d p.E p.HC hc_name_same (fun i => [a,b,p.ω,p.f,p.g].get i) ↔
      GhPredEq p.R p.P a b := by
  let ρ : Env p.raw 2 := ⟨Fin.cases ⟨a,aR⟩ (fun _ => ⟨b,bR⟩),fun _ => ⟨a,aR⟩⟩
  let v : Fin 5 → M.Domain := fun i => [a,b,p.ω,p.f,p.g].get i
  unfold hc_name_same
  have read := hc_name_query_truth Z p.trans p.real p.cover p.wH p.fH p.gH p.read p.hne
    (Formula.extensionalEq (.bound 0) (.bound 1))
      (by decide) (fun i => i.succ.succ) (fun i => i.castAdd 3) v
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))) ρ
      (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  refine read.trans ?_
  refine (Formula.satisfies_extensionalEq_iff ρ (.bound 0) (.bound 1)).trans ?_
  exact ⟨fun h t ht => h ⟨t,ht⟩,fun h t => h t.val t.property⟩

/-- Bounded row access can be called from the HC chart formulas
without assuming the actual omega-indexed graph is an HC object. -/
noncomputable def hc_packed_row_m : Kh_form_m 6 :=
  Kh_form_m.of_formula_l (ghPackedRow_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5)) (ghPackedRow_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl)

theorem hc_packed_row_truth (p : GhNameQueryData Z) {c i a : M.Domain}
    (cH : p.HC c) (iH : p.HC i) (aH : p.HC a) :
    Kh_truth_d p.E p.HC hc_packed_row_m (fun j => [p.ω,p.f,p.g,c,i,a].get j) ↔
      GhPackedRow p.ω p.f p.g c i a := by
  let v : Fin 6 → M.Domain := fun j => [p.ω,p.f,p.g,c,i,a].get j
  have own : ∀ j, p.HC (v j) := Fin.cases p.wH (Fin.cases p.fH (Fin.cases p.gH
    (Fin.cases cH (Fin.cases iH (Fin.cases aH (fun j => j.elim0))))))
  unfold hc_packed_row_m
  exact (kh_delta0_truth_l Z.1 p.E p.trans _ _ (ghPackedRow_delta ..) v own p.wH).trans
    (ghPackedRow_sat_l Z.1 ⟨v, fun _ => p.ω⟩ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5))

#print axioms gh_decode_packed_chart
#print axioms gh_encode_packed_chart
#print axioms hc_name_same_truth
#print axioms hc_packed_row_truth
end UltimateL.Intro.RankMarker

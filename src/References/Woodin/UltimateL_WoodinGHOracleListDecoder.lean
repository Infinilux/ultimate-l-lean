import UltimateL_WoodinGHOrdinalNameFibers
import UltimateL_WoodinGHCountableUnion

/-! A bounded second-order search is enough for the pointwise trace
presentation. The actual set-of-reals certificate may change from real
to real. Only the pool of candidate oracles is enumerated, not their
presentations, and only one sign of the edge code has to be read. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/- The three real parameters need not be OD. -/
def GhOracleListReads (w R θ x f g : M.Domain) (h : M.Domain → Prop) : Prop :=
  ∃ (φ : Rt_form_m 4) (C F : M.Domain), M.IsSetFunctionFromTo J F w C ∧
    (∀ i D, Rd_entry_d i D F → GhPresented Z w R θ D) ∧
    ∀ r, M.mem r R → (h r ↔ ∃ i, M.mem i w ∧ ∃ D, Rd_entry_d i D F ∧
      Rt_truth_d D R φ (fun j => [r,x,f,g].get j))

private def ghOracleSlots (j : Fin 4) : Term 8 :=
  [.bound 1,.bound 5,.bound 6,.bound 7].get j

private noncomputable def ghOracleRow (φ : Rt_form_m 4) : Formula 1 7 :=
  .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
    (rt_lower_m φ .newest (.bound 4) ghOracleSlots))

private theorem ghOracleClosed (φ : Rt_form_m 4) : (ghOracleRow φ).FreeClosed :=
  ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,rt_lower_closed_l φ _ _ ghOracleSlots rfl rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))⟩

private noncomputable def ghOracleSchema (φ : Rt_form_m 4) : BinarySchema 5 :=
  ⟨closedₛ[ghOracleClosed φ] ghOracleRow φ⟩

variable {w R θ x f g E P : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
include real ad dc th in
set_option maxHeartbeats 1600000 in
theorem gh_oracle_list_pointclass {h : M.Domain → Prop}
    (xr : M.mem x R) (fr : M.mem f R) (gr : M.mem g R)
    (pool : GhOracleListReads Z w R θ x f g h) :
    GhPointclass Z w R θ h := by
  obtain ⟨φ,C,F,fn,pres,pass⟩ := pool
  let ρ : Env M 5 := ⟨fun j => [F,R,x,f,g].get j,fun _ => w⟩
  have truth i r : (ghOracleSchema φ).denote ρ i r ↔
      ∃ D, Rd_entry_d i D F ∧ Rt_truth_d D R φ (fun j => [r,x,f,g].get j) := by
    simp only [ghOracleSchema,schema_read,ghOracleRow,Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,rt_lower_sat_l Z.1]
    refine exists_congr fun D => and_congr Iff.rfl ?_
    have eq : (fun j => (ghOracleSlots j).eval (((ρ.push i).push r).push D)) =
      fun j => [r,x,f,g].get j :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))
    exact Iff.of_eq (congrArg (Rt_truth_d D R φ) eq)
  obtainₛ U,un := ⟪w ∪ R⟫
  obtain ⟨W,_,read⟩ := ZF.exists_setRelationOn_of_denote Z J (ghOracleSchema φ) ρ U
  have row i (iw : M.mem i w) r (rr : M.mem r R) :
      Rd_entry_d i r W ↔ ∃ D, Rd_entry_d i D F ∧ Rt_truth_d D R φ (fun j => [r,x,f,g].get j) := by
    exact (read i r).trans ((and_iff_right ((un i).mpr (.inl iw))).trans
      ((and_iff_right ((un r).mpr (.inr rr))).trans (truth i r)))
  have each i (iw : M.mem i w) : GhPointclass Z w R θ (fun r => Rd_entry_d i r W) := by
    obtain ⟨D,_,iD⟩ := fn.2.2 i iw
    let body (r a b c : M.Domain) := Rt_truth_d D R φ (fun j => [r,a,b,c].get j)
    have pc {a b c d : M.Domain → M.Domain}
        (na : GhRealName (M:=M) w a) (nb : GhRealName (M:=M) w b)
        (nc : GhRealName (M:=M) w c) (nd : GhRealName (M:=M) w d) :
        GhPointclass Z w R θ (fun z => body (a z) (b z) (c z) (d z)) := by
      apply gh_relative_projective_pointclass Z real ad dc th (pres i D iD) φ
        (fun z j => [a z,b z,c z,d z].get j)
      exact Fin.cases na (Fin.cases nb (Fin.cases nc (Fin.cases nd (fun j => j.elim0))))
    apply gh_pc_congr Z (gh_pc_pin_three Z real ad dc th xr fr gr body @pc)
    intro r rf
    rw [row i iw r ((real.2 r).mpr (fn0_function_l K rf))]
    refine ⟨fun ok => ⟨D,iD,ok⟩,?_⟩
    rintro ⟨B,iB,ok⟩
    rw [fn.1.2 i B D iB iD] at ok
    exact ok
  apply gh_pc_congr Z (gh_pc_union Z real (gh_countable_union Z real ad dc th) each)
  intro r rf
  have rr := (real.2 r).mpr (fn0_function_l K rf)
  exact (exists_congr fun i => and_congr_right fun iw => row i iw r rr).trans (pass r rr).symm

include real ad dc th in
theorem gh_decoder_of_one_signed_oracle_list
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (code : GhSelectedCode (M:=M) w R f g x E P) (mark : GhMarked Z w R f g P)
    (cover : GhOracleListReads Z w R θ x f g (fun r => M.mem r E) ∨
      GhOracleListReads Z w R θ x f g (fun r => ¬ M.mem r E)) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  apply (gh_decoder_witness_code Z real dc idx xr).mpr
  refine ⟨E,P,gh_presented_of_pc Z real code.1 ?_,code,mark⟩
  rcases cover with pos|neg
  · exact gh_oracle_list_pointclass Z real ad dc th xr fr gr pos
  · exact gh_pc_congr Z (gh_pc_not Z real ad dc th
      (gh_oracle_list_pointclass Z real ad dc th xr fr gr neg))
      (fun _ _ => Classical.not_not)

/-- This is a sufficient input, not an assertion of a countable bound
for arbitrary second-order certificates. Both the edge code and the
side with bounded witnesses may be chosen afresh for each problem. -/
def GhTracedOracleSelection : Prop := GhTraced fun {L} Z R =>
  ∀ w r f g x, GhCodeProblem Z R w r f g x →
    ∀ θ, Theta (kp_pair_l (ZF.modelsKP Z)) R θ →
      ∃ E P, GhSelectedCode (M:=L) w.val R f.val g.val x.val E P ∧
        GhMarked Z w.val R f.val g.val P ∧
        (GhOracleListReads Z w.val R θ x.val f.val g.val (fun u => L.mem u E) ∨
         GhOracleListReads Z w.val R θ x.val f.val g.val (fun u => ¬ L.mem u E))

theorem gh_trace_presentation_of_oracle_lists (select : GhTracedOracleSelection) :
    GhTracePresentation := by
  intro V C cnt pc tr ω R A S hr sub ub t D w r f g x problem θ th
  let B := la_model_zf_l S D t.transitive
  let i := ghHodIncl B
  let W := ZFC.models_zf_l (hod_zfc B)
  obtain ⟨E,P,code,mark,cover⟩ := select V C cnt pc tr hr sub ub t w r f g x problem θ th
  obtain ⟨upper,lower,idx,xr,_⟩ := problem
  have ui := idx.image_l W B i.map i.inj i.full lower.1
  have xx := real_image B i.inj i.full W lower upper xr
  obtain ⟨φ,cl,Y,pass,pres⟩ := gh_decoder_of_one_signed_oracle_list B upper
    (gh_trace_ad V C cnt pc tr hr sub ub t) (gh_relative_dc C hr sub t _ upper.1)
    th ui xx code mark cover
  exact ⟨φ,cl,Y,pres,pass⟩

#print axioms gh_trace_presentation_of_oracle_lists

#print axioms gh_oracle_list_pointclass
#print axioms gh_decoder_of_one_signed_oracle_list
end UltimateL.Intro.RankMarker

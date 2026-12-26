import UltimateL_WoodinGHNormStageFunction
/-! The actual packed family at a limit selected stage is a member of that
stage (hence already a member at an earlier index over the same seed).
The selected stage is not identified with the old cut. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

private set_predicate FunctionCell / functionCell_m (w R f g F c) in M :=
  ⟪∃ r ∈ R, ∃ z ∈ R, GhCodePair(w,f,g,r,z,c) ∧
    ∃ p ∈ F, ∃ a ∈ p, ∃ Y ∈ a, rd_entry0_sat_l(r,Y,F) ∧ z ∈ Y⟫

private theorem code_delta {n} (w f g a b c : Term n) :
    (ghCodePair_m w f g a b c).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

private theorem cell_delta {n} (w R f g F c : Term n) :
    (functionCell_m w R f g F c).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (code_delta ..) (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.mem _ _)))))))

private theorem cell_pack {w R f g F c : M.Domain} :
    FunctionCell (M:=M) w R f g F c ↔ ∃ r z, M.mem r R ∧ M.mem z R ∧
      GhCodePair w f g r z c ∧ ∃ Y, Rd_entry_d r Y F ∧ M.mem z Y := by
  constructor
  · rintro ⟨r,rr,z,zr,pair,_,_,_,_,Y,_,edge,mem⟩
    exact ⟨r,z,rr,zr,pair,Y,edge,mem⟩
  · rintro ⟨r,z,rr,zr,pair,Y,edge,mem⟩
    obtain ⟨p,hp,pF⟩ := edge
    obtain ⟨a,ap,Ya⟩ := (kpair_union_l M hp Y).mpr (.inr rfl)
    exact ⟨r,rr,z,zr,pair,p,pF,a,ap,Y,Ya,⟨p,hp,pF⟩,mem⟩

theorem gh_norm_rud_family_stage {w R f g U t D : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (tr : M.TransitiveSet U) (rud : Rd_closed_d U)
    (rU : M.mem R U) (tU : M.mem t U) (dr : M.MemberSubset D R)
    (read : ∀ r z c, M.mem r R → M.mem z R → GhCodePair w f g r z c →
      (M.mem c D ↔ St_d U ghNormODRealRead_m (fun i=>[z,r,t].get i))) :
    M.mem D U := by
  obtain ⟨C₀,coreU,wu,core⟩ := gh_rud_closed_real_core Z real rud rU
  have inc := tr R rU
  have inside : M.mem D U := by
    classical
    by_cases pos : ∃ c, M.mem c D
    · obtain ⟨c,cd⟩ := pos
      obtain ⟨r,rr,z,zr,pair⟩ := gh_ready_pair_onto Z real idx (dr c cd)
      obtain ⟨F,_,fen,lookup⟩ := gh_norm_stage_single_function Z tr rud real.1 wu tU
        (inc r rr) (inc z zr) ((read r z c rr zr pair).mp cd)
      have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
      have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
      let φ : Delta0UnarySchema 5 := {
        code := closedₛ functionCell_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
        delta0 := deltaₛ cell_delta .. }
      let ρ : Env M 5 := ⟨fun i=>[w,R,f,g,F].get i,fun _=>w⟩
      obtain ⟨W,wU,trans,Wbase,Wfields⟩ := rd_finite_enclosed_l K rud coreU core.1 [w,F] (by
        intro v hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl|rfl
        · exact rd_transitive_enclosed_l K rud wu (real.1.transitive K)
        · exact fen)
      have rW := Wbase R core.2.1
      obtain ⟨Q,qu,law⟩ := rd_separation_l K rud tr wU trans φ ρ
        (Fin.cases (Wfields w (by simp)) (Fin.cases rW (Fin.cases (trans R rW f fr) (Fin.cases
          (trans R rW g gr) (Fin.cases (Wfields F (by simp)) (fun i=>i.elim0)))))) rW
      have eq : D=Q := by
        apply Z.1.eq_of_same_members
        intro j
        have val : M.mem j Q ↔ M.mem j R ∧ FunctionCell (M:=M) w R f g F j := by
          rw [law]; simp only [φ,schema_read,functionCell_sat_l Z.1]; rfl
        rw [val,cell_pack]
        constructor
        · intro jd
          obtain ⟨a,ar,b,br,ab⟩ := gh_ready_pair_onto Z real idx (dr j jd)
          exact ⟨dr j jd,a,b,ar,br,ab,(lookup a b (inc a ar) (inc b br)).mp ((read a b j ar br ab).mp jd)⟩
        · rintro ⟨_,a,b,ar,br,ab,yes⟩
          exact (read a b j ar br ab).mpr ((lookup a b (inc a ar) (inc b br)).mpr yes)
      exact eq ▸ qu
    · obtain ⟨Q,qU,diff⟩ := rud.exists_l K .diff rU rU rU
      have eq : D=Q := Z.1.eq_of_same_members _ _ (fun c =>
        iff_of_false (fun cd => pos ⟨c,cd⟩) (fun cq => ((diff c).mp cq).2 ((diff c).mp cq).1))
      exact eq ▸ qU
  exact inside

include Z in
private theorem positive_level_rud {S β U : M.Domain} (lev : Ja_d S β U)
    (nz : ∃ i, M.mem i β) : Rd_closed_d U := by
  rcases js_ordinal_cases_l Z.1 lev.1 with zero|⟨a,ab,succ⟩|lim
  · obtain ⟨i,ib⟩ := nz
    exact (zero i ib).elim
  · obtain ⟨V,v⟩ := ja_value_exists_l S (ZF.models_kpi_l Z) a
    exact (jh_step_spec_l (ZF.models_kpi_l Z)
      (ja_successor_l S (ZF.models_kpi_l Z) (lev.1.mem ab) succ v lev.2)).1
  · exact plain_jensen_limit_rud Z lim lev

/-- For the literal family read by the verified validator, not merely
a family with some hypothetical agreement law. The lower index when
the selected stage is limit uses the identical seed throughout. -/
theorem gh_packed_family_selected_stage {b : Basis M} {R x f g H B P S β U t D : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (ad : AD_d J)
    (xr : M.mem x R) (pack : GhPackedRead R x f g D ghNormFinalValid ghNormFinalEval)
    (sel : GhNormCanonicalFrame Z (b:=b) R
      (GhNormActualRaw Z (ghNormExternalEval ghNormActualWindowRead) b.w R b.T x f g)
      H B P S β U t) (nz : ∃ i, M.mem i β) :
    M.mem D U ∧ (M.IsLimitOrdinal β →
      ∃ α V, M.mem α β ∧ Relative.Ja_value_d S α V ∧ M.mem D V) := by
  let ev := ghNormExternalEval ghNormActualWindowRead
  have selected : GhNormSelected Z (b:=b) R x f g H := ⟨B,P,S,β,U,t,sel⟩
  obtain ⟨A,Q,O,C,lanes,vc⟩ := gh_norm_final_valid_exists Z bs dc idx ad xr selected
  have value := pack.2 C vc
  have dr : M.MemberSubset D R := fun z zd => ((value z).mp zd).1
  have ss := sel.genuine.seed
  have rS : M.mem R S := by
    obtain ⟨p,pv,ts,ps,_⟩ := ss
    exact ts p ps R ((pv R).mpr (.inr rfl))
  have level := sel.genuine.level
  have ru := ja_seed_l S (ZF.models_kpi_l Z) level.2 R rS
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) ss.transitive level.2
  have rd := positive_level_rud Z level nz
  have inside : M.mem D U := by
    apply gh_norm_rud_family_stage Z bs.reals idx tr rd ru sel.genuine.tagInLevel dr
    intro r z c rr zr cp
    have cr := (bs.reals.2 c).mpr (fn0_function_l K cp.1)
    exact (value c).trans ((and_iff_right cr).trans
      ((gh_norm_packed_eval_exact Z bs.reals idx xr cr lanes ev).trans
      (gh_norm_selected_stage_read Z bs idx xr sel rr zr cp)))
  refine ⟨inside,fun lim=>?_⟩
  obtain ⟨α,lt,V,l,dv⟩ := (ja_limit_l S (ZF.models_kpi_l Z) lim level.2 D).mp inside
  exact ⟨α,V,lt,l,dv⟩

#print axioms gh_norm_rud_family_stage
#print axioms gh_packed_family_selected_stage
end UltimateL.Intro.RankMarker

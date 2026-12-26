import UltimateL_WoodinGHNormKeyMinimumAt
import UltimateL_WoodinGHNormConcreteRank
import UltimateL_WoodinGHNormRawMainMinimum
import UltimateL_WoodinGHNormFinalArithmetic
import UltimateL_WoodinGHNormSelectedBasis

/-! The real verifier for the actual canonical family. Its only free
real variables are x,f,g; arithmetic names, chart names and the
identity code are bound, and all helper oracles are read from separate
lanes. No legality or agreement hypothesis is supplied to the verifier. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead

private noncomputable def choiceEval : Rt_form_m 4 := ghNormExternalEval ghNormActualWindowRead

private noncomputable def choiceRaw {k} (a : Fin 3 → Fin k) (p q : Fin k)
    (u : Fin 7 → Fin k) (ns : Fin 10 → Fin k) : Rt_form_m k :=
  ghNormMainLaneAt (ghNormRawAt choiceEval a p q ns (ghNormSignedGood_t p q u)
    (ghNormSignedAsk_t p q u)) id p q

private noncomputable def choiceMain {k} (a : Fin 3 → Fin k) (p q : Fin k)
    (u : Fin 7 → Fin k) : Rt_form_m k :=
  ghNormMainLaneAt (ghNormRawMainMinimum choiceEval a p q u) id p q

private noncomputable def choiceEcho {k} (p q c₀ : Fin k) (u : Fin 7 → Fin k) : Rt_form_m k :=
  ghNormMainLaneAt (ghNormIdentityAt c₀ (ghNormSignedGood_t p q u) (ghNormSignedAsk_t p q u))
    id p q

private noncomputable def choiceKey {k} (a : Fin 3 → Fin k) (p q c₀ : Fin k)
    (u : Fin 7 → Fin k) (ns : Fin 10 → Fin k) : Rt_form_m k :=
  ghNormKeyMinimumAt choiceEval a p q c₀ ns u

private noncomputable def choiceBody {k} (a : Fin 3 → Fin k) (p q c₀ : Fin k)
    (u : Fin 7 → Fin k) (ns : Fin 10 → Fin k) : Rt_form_m k :=
  .conj (ghNormThreeLanes_t p q)
    (.conj (ghNormFinalArithmetic_t p q u)
      (.conj (choiceRaw a p q u ns)
        (.conj (choiceMain a p q u)
          (.conj (choiceEcho p q c₀ u)
            (.conj (ghNormConcreteJCheck_t p q u) (choiceKey a p q c₀ u ns))))))

section
variable {k : Nat} {b : Basis M} {R f g H A Q C AT AG : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (ad : AD_d J)
    (lanes : GhNormThreeLanes (M:=M) b.w R f g H A Q (ghNormPackedLanes Z b.w R f g A H) C)
    (arith : GhNormArithmeticDiagram Z b b.w R f g AT A AG)
    (a : Fin 3 → Fin k) (p q c₀ : Fin k) (u : Fin 7 → Fin k) (ns : Fin 10 → Fin k)
    (v : Fin k → M.Domain) (vf : v p=f) (vg : v q=g) (vr : ∀ i,M.mem (v i) R)
    (slots : v ∘ a = fun i => [v (a 0),f,g].get i)
    (names : ∀ i,Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) AG)

include bs idx lanes vf vg vr in
private theorem choice_lift (φ : Rt_form_m k) :
    Rt_truth_d C R (ghNormMainLaneAt φ id p q) v ↔
      Rt_truth_d (ghNormPackedLanes Z b.w R f g A H) R φ v :=
  gh_norm_tagged_main_at Z bs.reals idx (fun z h => ((lanes.inner z).mp h).1) lanes.rankSubset
    lanes.outer φ id p q v vf vg vr

include bs dc idx ad lanes arith vf vg vr slots names in
private theorem choice_raw_exact :
    Rt_truth_d C R (choiceRaw a p q u ns) v ↔
      ∃ T L G o, GhNormNamedShape (M:=M) b.w R f g H T L G ns v o ∧
        GhNormSeedDownset Z R b.T (o 1) (o 2) ∧
        GhNormAdmittedPass Z choiceEval b.w R b.T (v (a 0)) f g H :=
  (choice_lift Z bs idx lanes p q v vf vg vr _).trans
    (gh_norm_concrete_raw_at Z bs dc idx ad lanes.mainSubset arith choiceEval a p q ns u v
      vf vg vr slots names)

include bs dc idx ad lanes arith vf vg vr slots names in
private theorem choice_main_exact :
    Rt_truth_d C R (choiceMain a p q u) v ↔
      ∀ r Y B β t, GhNormConeReal Z (b:=b) R H r Y →
        GhNormEligible Z R b.T (GhNormActualRaw Z choiceEval b.w R b.T (v (a 0)) f g) Y B β t →
        GhSignedReducible Z R b.T H Y :=
  (choice_lift Z bs idx lanes p q v vf vg vr _).trans
    (gh_norm_raw_main_minimum_exact Z bs dc idx ad lanes.mainSubset arith choiceEval a p q u v
      vf vg vr slots names)

include bs idx lanes arith vf vg vr names in
private theorem choice_echo_exact :
    Rt_truth_d C R (choiceEcho p q c₀ u) v ↔ GhNormSignedCodeCell (b:=b) R f g H (v c₀) H :=
  (choice_lift Z bs idx lanes p q v vf vg vr _).trans
    (gh_norm_identity_at_exact Z c₀
      (gh_norm_concrete_cone_template Z arith bs.reals idx p q u v vf vg vr names)
      lanes.mainSubset (vr c₀))

include bs dc idx ad lanes arith vf vg vr slots names in
private theorem choice_key_exact {T L G : M.Domain} {o : Fin 10 → M.Domain}
    (current : GhNormNamedShape (M:=M) b.w R f g H T L G ns v o)
    (ident : GhNormSignedCodeCell (b:=b) R f g H (v c₀) H)
    (checked : Rt_truth_d C R (ghNormConcreteJCheck_t p q u) v) :
    Rt_truth_d C R (choiceKey a p q c₀ u ns) v ↔
      ∀ r H' B' β' t', GhNormConeReal Z (b:=b) R H r H' → GhSignedReducible Z R b.T H H' →
        GhNormEligible Z R b.T (GhNormActualRaw Z choiceEval b.w R b.T (v (a 0)) f g) H' B' β' t' →
        ¬ GhNormEarlierKey Z R b.T B' β' t' (o 1) (o 4) (o 6) :=
  gh_norm_key_minimum_at_exact Z bs dc idx ad arith lanes choiceEval a p q c₀ ns u v vf vg vr
    slots names current ident checked

include bs dc idx ad lanes arith vf vg vr slots names in
private theorem choice_selected_of_checks
    (raw : Rt_truth_d C R (choiceRaw a p q u ns) v)
    (mH : Rt_truth_d C R (choiceMain a p q u) v)
    (echo : Rt_truth_d C R (choiceEcho p q c₀ u) v)
    (jOK : Rt_truth_d C R (ghNormConcreteJCheck_t p q u) v)
    (mK : Rt_truth_d C R (choiceKey a p q c₀ u ns) v) :
    GhNormSelected Z (b:=b) R (v (a 0)) f g H := by
  obtain ⟨T,L,G,o,shape,down,pass⟩ :=
    (choice_raw_exact Z bs dc idx ad lanes arith a p q u ns v vf vg vr slots names).mp raw
  have e := (choice_echo_exact Z bs idx lanes arith p q c₀ u v vf vg vr names).mp echo
  have semRaw := gh_norm_shape_inhabits_raw Z bs.reals lanes.mainSubset (fun i=>vr (ns i))
    choiceEval shape down pass
  have gen := gh_norm_chart_core_frame Z bs.reals lanes.mainSubset down (shape.full ▸ shape.core)
  exact ⟨o 1,o 2,o 3,o 4,o 5,o 6,semRaw,gen,
    (choice_main_exact Z bs dc idx ad lanes arith a p q u v vf vg vr slots names).mp mH,
    (choice_key_exact Z bs dc idx ad lanes arith a p q c₀ u ns v vf vg vr slots names shape e jOK).mp mK⟩

end

/-- Fixed arities: the 18 witnesses are seven arithmetic names, ten
current chart names, and one signed identity code. The old variables
remain the original three reals. -/
private def cvArg (i : Fin 3) : Fin (3+18) := ghNormOldIx 18 i
private def cvArith (i : Fin 7) : Fin (3+18) := ghNormNameIx 18 (Fin.castAdd 11 i)
private def cvName (i : Fin 10) : Fin (3+18) := ghNormNameIx 18 (Fin.natAdd 7 (Fin.castAdd 1 i))
private def cvEcho : Fin (3+18) := ghNormNameIx 18 17

noncomputable def ghNormFinalValid : Rt_form_m 3 :=
  ghNormExistsBlock 18 (choiceBody cvArg (cvArg 1) (cvArg 2) cvEcho cvArith cvName)

noncomputable def ghNormFinalEval : Rt_form_m 4 := ghNormPackedEval_t choiceEval

private theorem cv_arg_eq (x f g : M.Domain) (n : Fin 18 → M.Domain) :
    let v := ghNormBlockVals 18 n (fun i : Fin 3 => [x,f,g].get i)
    v ∘ cvArg = fun i : Fin 3 => [x,f,g].get i :=
  funext (gh_norm_block_old n (fun i : Fin 3 => [x,f,g].get i))

/-- Every accepted real oracle, not just the one constructed below, is
a checked encoding of an actually selected main certificate. -/
theorem gh_norm_final_valid_sound {b : Basis M} {R x f g C : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (ad : AD_d J)
    (xr : M.mem x R) (valid : GhNormCertValid R x f g ghNormFinalValid C) :
    ∃ H A Q O, GhNormThreeLanes (M:=M) b.w R f g H A Q O C ∧ GhNormSelected Z (b:=b) R x f g H := by
  let args : Fin 3 → M.Domain := fun i => [x,f,g].get i
  have fr := (bs.reals.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (bs.reals.2 g).mpr (fn0_function_l K idx.snd)
  have argsR : ∀ i, M.mem (args i) R := Fin.cases xr (Fin.cases fr (Fin.cases gr (fun i => i.elim0)))
  obtain ⟨n,nr,checked⟩ := (gh_norm_exists_block_exact C R _ args).mp valid.2
  let v := ghNormBlockVals 18 n args
  have vr : ∀ i,M.mem (v i) R := gh_norm_block_real n args nr argsR
  have vex : v ∘ cvArg = args := cv_arg_eq x f g n
  have vx : v (cvArg 0)=x := congrFun vex 0
  have vf : v (cvArg 1)=f := congrFun vex 1
  have vg : v (cvArg 2)=g := congrFun vex 2
  have slots : v ∘ cvArg = fun i => [v (cvArg 0),f,g].get i := by rw [vx];exact vex
  change Rt_truth_d C R (choiceBody cvArg (cvArg 1) (cvArg 2) cvEcho cvArith cvName) v at checked
  obtain ⟨clean,ar,raw,mm,echo,jk,key⟩ := checked
  obtain ⟨H,A,Q,O,lanes⟩ :=
    (gh_norm_three_lanes_exact Z bs.reals idx valid.1 (cvArg 1) (cvArg 2) v vf vg vr).mp clean
  obtain ⟨b',AT,AG,arithBase,bs',bw,fields⟩ :=
    (gh_norm_final_arithmetic_exact Z bs.reals dc idx lanes (cvArg 1) (cvArg 2) cvArith v vf vg vr).mp ar
  have dc' : Dc_d J b'.w := bw.symm ▸ dc
  have idx' : Kc_index_d J b'.w f g := bw.symm ▸ idx
  have lanes' : GhNormThreeLanes (M:=M) b'.w R f g H A Q O C := bw.symm ▸ lanes
  have arB : GhNormChartBase (M:=M) b'.w R f g AT A AG := bw.symm ▸ arithBase
  have arith : GhNormArithmeticDiagram Z b' b'.w R f g AT A AG :=
    ⟨bs',rfl,gh_norm_certificate_of_base Z bs'.reals idx' arB,fun i => v (cvArith i),
      fun i => ⟨vr (cvArith i),fields i⟩⟩
  have exactO := gh_norm_three_lanes_ordinary Z lanes'
  have mk := choice_selected_of_checks Z bs' dc' idx' ad (exactO ▸ lanes') arith cvArg
    (cvArg 1) (cvArg 2) cvEcho cvArith cvName v vf vg vr slots fields raw mm echo jk key
  exact ⟨H,A,Q,O,lanes,gh_norm_selected_basis_transfer Z bs bs' (vx ▸ mk)⟩

/-- A genuine semantic selection yields one actual checked packet. Existence
of the helpers and all bound real names is proved, not imposed on H. -/
theorem gh_norm_final_valid_exists {b : Basis M} {R x f g H : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (ad : AD_d J)
    (xr : M.mem x R) (selected : GhNormSelected Z (b:=b) R x f g H) :
    ∃ A Q O C, GhNormThreeLanes (M:=M) b.w R f g H A Q O C ∧
      GhNormCertValid R x f g ghNormFinalValid C := by
  obtain ⟨b',AT,A,AG,an,arithBase,bs',bw,anr,amap⟩ :=
    gh_norm_arithmetic_named_helper_exists Z bs.reals idx
  have dc' : Dc_d J b'.w := bw.symm ▸ dc
  have idx' : Kc_index_d J b'.w f g := bw.symm ▸ idx
  have arB : GhNormChartBase (M:=M) b'.w R f g AT A AG := bw.symm ▸ arithBase
  have arith : GhNormArithmeticDiagram Z b' b'.w R f g AT A AG :=
    ⟨bs',rfl,gh_norm_certificate_of_base Z bs'.reals idx' arB,an,fun i=>⟨anr i,amap i⟩⟩
  obtain ⟨B,P,S,β,D,t,sel⟩ := gh_norm_selected_basis_transfer Z bs' bs selected
  have hR := sel.genuine.mainSubset
  obtain ⟨pass,n,T,L,G,o,nr,sh,hB,hβ,ht,down⟩ :=
    (gh_norm_raw_key_named_iff Z bs' hR choiceEval).mp sel.legal_core
  have same : GhSignedReducible Z R b'.T H H :=
    (gh_signed_iff_either_reduces Z bs'.reals bs'.finite hR).mpr (.inl (reduces_refl Z bs'.reals))
  obtain ⟨c,cell⟩ := gh_norm_signed_code_cell_complete Z bs' idx' same
  let args : Fin 3 → M.Domain := fun i => [x,f,g].get i
  let w : Fin 18 → M.Domain := fun i =>
    Fin.addCases (fun j : Fin 17 => Fin.addCases an n j) (fun _ : Fin 1 => c) i
  have wR : ∀ i,M.mem (w i) R := by
    intro i
    refine @Fin.addCases 17 1 (fun i => M.mem (w i) R) ?_ ?_ i
    · intro j
      change M.mem (Fin.addCases (fun k : Fin 17 => Fin.addCases an n k)
        (fun _ : Fin 1 => c) (Fin.castAdd 1 j)) R
      rw [Fin.addCases_left]
      refine @Fin.addCases 7 10 (fun j : Fin 17 => M.mem (Fin.addCases an n j) R) ?_ ?_ j
      · intro k
        rw [Fin.addCases_left]
        exact anr k
      · intro k
        rw [Fin.addCases_right]
        exact nr k
    · intro j
      change M.mem (Fin.addCases (fun k : Fin 17 => Fin.addCases an n k)
        (fun _ : Fin 1 => c) (Fin.natAdd 17 j)) R
      rw [Fin.addCases_right]
      exact cell.1
  let v := ghNormBlockVals 18 w args
  have fr := (bs'.reals.2 f).mpr (fn0_function_l K idx'.fst)
  have gr := (bs'.reals.2 g).mpr (fn0_function_l K idx'.snd)
  have vr : ∀ i,M.mem (v i) R := gh_norm_block_real w args wR
    (Fin.cases xr (Fin.cases fr (Fin.cases gr (fun i => i.elim0))))
  have vex : v ∘ cvArg = args := cv_arg_eq x f g w
  have vx : v (cvArg 0)=x := congrFun vex 0
  have vf : v (cvArg 1)=f := congrFun vex 1
  have vg : v (cvArg 2)=g := congrFun vex 2
  have slots : v ∘ cvArg = fun i => [v (cvArg 0),f,g].get i := by rw [vx];exact vex
  have va i : v (cvArith i)=an i := by
    rw [cvArith,show v (ghNormNameIx 18 (Fin.castAdd 11 i)) = w (Fin.castAdd 11 i)
      from gh_norm_block_name w args _]
    change Fin.addCases (fun j : Fin 17 => Fin.addCases an n j) (fun _ : Fin 1 => c)
      ((i.castAdd 10).castAdd 1) = an i
    rw [Fin.addCases_left,Fin.addCases_left]
  have vn i : v (cvName i)=n i := by
    rw [cvName,show v (ghNormNameIx 18 (Fin.natAdd 7 (Fin.castAdd 1 i))) =
      w (Fin.natAdd 7 (Fin.castAdd 1 i)) from gh_norm_block_name w args _]
    change Fin.addCases (fun j : Fin 17 => Fin.addCases an n j) (fun _ : Fin 1 => c)
      ((Fin.natAdd 7 i).castAdd 1) = n i
    rw [Fin.addCases_left,Fin.addCases_right]
  have ve : v cvEcho=c := by
    rw [cvEcho,show v (ghNormNameIx 18 17)=w 17 from gh_norm_block_name w args _]
    change Fin.addCases (fun j : Fin 17 => Fin.addCases an n j) (fun _ : Fin 1 => c) (Fin.natAdd 17 0) = c
    rw [Fin.addCases_right]
  have names i : Rd_entry_d (v (cvArith i)) (ghNormArithmeticValues b' R i) AG :=
    (va i).symm ▸ amap i
  have shape := gh_norm_named_shape_reindex (fun i => (vn i).symm) sh
  obtain ⟨Q,O,C,lanes,clean,jOK⟩ := gh_norm_concrete_j_packet_exists Z bs'.reals dc' idx'
    (cvArg 1) (cvArg 2) cvArith v vf vg vr hR arith.chart.sub
  have so := gh_norm_three_lanes_ordinary Z lanes
  have l' : GhNormThreeLanes (M:=M) b'.w R f g H A Q (ghNormPackedLanes Z b'.w R f g A H) C := so ▸ lanes
  have testA := (gh_norm_final_arithmetic_exact Z bs'.reals dc' idx' lanes
    (cvArg 1) (cvArg 2) cvArith v vf vg vr).mpr ⟨b',AT,AG,arB,bs',rfl,names⟩
  have testRaw := (choice_raw_exact Z bs' dc' idx' ad l' arith cvArg
    (cvArg 1) (cvArg 2) cvArith cvName v vf vg vr slots names).mpr
      ⟨T,L,G,o,shape,down,vx.symm ▸ pass⟩
  have testM := (choice_main_exact Z bs' dc' idx' ad l' arith cvArg
    (cvArg 1) (cvArg 2) cvArith v vf vg vr slots names).mpr (vx.symm ▸ sel.minimum_main)
  have ide : GhNormSignedCodeCell (b:=b') R f g H (v cvEcho) H := ve.symm ▸ cell
  have testI := (choice_echo_exact Z bs' idx' l' arith
    (cvArg 1) (cvArg 2) cvEcho cvArith v vf vg vr names).mpr ide
  have testK := (choice_key_exact Z bs' dc' idx' ad l' arith cvArg (cvArg 1) (cvArg 2)
    cvEcho cvArith cvName v vf vg vr slots names shape ide jOK).mpr
      (by rw [vx,hB,hβ,ht];exact sel.minimum_key)
  have hit : Rt_truth_d C R (choiceBody cvArg (cvArg 1) (cvArg 2) cvEcho cvArith cvName) v :=
    ⟨clean,testA,testRaw,testM,testI,jOK,testK⟩
  exact ⟨A,Q,O,C,bw ▸ lanes,fun z hz => ((lanes.outer z).mp hz).1,
    (gh_norm_exists_block_exact C R _ args).mpr ⟨w,wR,hit⟩⟩

/-- Close the canonical family from its actual semantic existence.
Both definitions use only the original x,f,g and no assumed verifier
or cross-certificate agreement is an input to this theorem. -/
theorem gh_norm_final_canonical_of_selected {b : Basis M} {R x f g H : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (ad : AD_d J)
    (xr : M.mem x R) (selected : GhNormSelected Z (b:=b) R x f g H) :
    ∃ D, GhNormCanonical Z b.w R b.T x f g D := by
  obtain ⟨A,Q,O,C,lanes,verified⟩ := gh_norm_final_valid_exists Z bs dc idx ad xr selected
  obtain ⟨B,P,S,β,D,t,chosen⟩ := selected
  have pass := (gh_norm_admitted_pass_iff Z choiceEval ..).mp chosen.legal_core.1
  apply gh_norm_canonical_from_certificates Z ghNormFinalValid ghNormFinalEval
  · exact ⟨C,verified,(gh_norm_packed_passing_iff Z bs.reals idx xr lanes choiceEval).mpr pass⟩
  · intro C C' vc vc' z zr
    obtain ⟨H,A,Q,O,l,sel⟩ := gh_norm_final_valid_sound Z bs dc idx ad xr vc
    obtain ⟨H',A',Q',O',l',sel'⟩ := gh_norm_final_valid_sound Z bs dc idx ad xr vc'
    exact (gh_norm_packed_eval_exact Z bs.reals idx xr zr l choiceEval).trans
      ((gh_norm_selected_all_real_agree Z bs ad idx xr sel sel' z zr).trans
        (gh_norm_packed_eval_exact Z bs.reals idx xr zr l' choiceEval).symm)

/-- 4-1-1(i) in the actual hard θ₀=Θ branch. Neither a legal oracle
nor a selected representative is assumed. -/
theorem gh_norm_final_hard_canonical {b : Basis M} {R x f g E A S U β ζ θ B Y : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (ad : AD_d J)
    (xr : M.mem x R) (th : Theta J R θ) (zero : GhNormThetaZero Z R θ)
    (hard : GhSlidingHard Z b.w R b.T x f g E A S U β ζ)
    (mn : GhDegreeMinimum Z R b.T) (br : M.MemberSubset B R)
    (source : Seed (M:=M) B R Y) (gen : ∀ y, La_d Y y) :
    ∃ D, GhNormCanonical Z b.w R b.T x f g D := by
  obtain ⟨H,selected,_⟩ := gh_norm_hard_selected_passing Z bs idx xr th zero hard mn br source gen
  exact gh_norm_final_canonical_of_selected Z bs dc idx ad xr selected

#print axioms gh_norm_final_valid_sound
#print axioms gh_norm_final_valid_exists
#print axioms gh_norm_final_hard_canonical
end UltimateL.Intro.RankMarker

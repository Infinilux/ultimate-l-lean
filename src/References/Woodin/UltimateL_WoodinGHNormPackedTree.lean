import UltimateL_WoodinGHNormPackedTreeSyntax

/-! Strengthen the canonical-family construction by retaining its
all-oracle read law. This makes the *actual* graph low before any
semiscale is assumed. The last theorem explicitly lists the scale input. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

def GhPackedRead (R x f g D : M.Domain) (valid : Rt_form_m 3) (ev : Rt_form_m 4) : Prop :=
  (∃ H, GhNormCertValid R x f g valid H) ∧
    ∀ H, GhNormCertValid R x f g valid H →
      ∀z, M.mem z D ↔ M.mem z R ∧ GhNormCertValue R x f g ev H z

/-- The separation argument of gh_norm_canonical_from_certificates,
retaining equality of the set read from every valid certificate. -/
theorem gh_packed_read_of_certificates {w R I x f g : M.Domain}
    (valid : Rt_form_m 3) (eval : Rt_form_m 4)
    (exists_pass : ∃ H, GhNormCertValid R x f g valid H ∧ GhNormCertPassingRow Z w R I x f g eval H)
    (agree : ∀ H H', GhNormCertValid R x f g valid H → GhNormCertValid R x f g valid H' →
      ∀ c, M.mem c R → (GhNormCertValue R x f g eval H c ↔ GhNormCertValue R x f g eval H' c)) :
    ∃ D, GhNormCanonical Z w R I x f g D ∧ GhPackedRead R x f g D valid eval := by
  obtain ⟨H,hH,r,E,rr,er,row,hit,least⟩ := exists_pass
  let v : Fin 3 → M.Domain := fun i => [x,f,g].get i
  let t : Fin 4 → Term 6 := Fin.cases .newest (fun i => .bound i.succ.succ.succ)
  let φ : UnarySchema 5 := ⟨closedₛ[rt_lower_closed_l eval (.bound 1) (.bound 2)
      t rfl rfl (Fin.cases rfl (fun _ => rfl))] rt_lower_m eval (.bound 1) (.bound 2) t⟩
  let ρ : Env M 5 := ⟨Fin.cases H (Fin.cases R v),fun _ => R⟩
  obtain ⟨D,law⟩ := ZF.separates_l Z φ ρ R
  have read z : M.mem z D ↔ M.mem z R ∧ GhNormCertValue R x f g eval H z := by
    refine (law z).trans (and_congr_right fun _ => ?_)
    simp only [φ,schema_eval,rt_lower_sat_l Z.1]
    have a : (fun i => (t i).eval (ρ.push z)) =
        Fin.cases z v := funext (Fin.cases rfl (fun _ => rfl))
    exact Iff.of_eq (congrArg (Rt_truth_d H R eval) a)
  have args H' c : Rt_truth_d H' R (ghNormRtRename Fin.succ valid) (Fin.cases c v) ↔
      Rt_truth_d H' R valid v := by
    simpa only [Function.comp_def, Fin.cases_succ] using
      (gh_norm_rt_rename H' R valid Fin.succ (Fin.cases c v))
  have uniform : GhPackedRead R x f g D valid eval := by
    refine ⟨⟨H,hH⟩,?_⟩
    intro P hp z
    exact (read z).trans (and_congr_right fun zr => agree H P hH hp z zr)
  refine ⟨D,⟨fun z hz => ((read z).mp hz).1,?_,?_,?_⟩,uniform⟩
  · refine ⟨.conj (ghNormRtRename Fin.succ valid) eval,?_⟩
    intro z zr
    constructor
    · intro zd
      exact ⟨H,hH.1,(args H z).mpr hH.2,((read z).mp zd).2⟩
    · rintro ⟨H',hsub,hval,hread⟩
      exact (read z).mpr ⟨zr,(agree H H' hH ⟨hsub,(args H' z).mp hval⟩ z zr).mpr hread⟩
  · refine ⟨.conj (ghNormRtRename Fin.succ valid) (.neg eval),?_⟩
    intro z zr
    constructor
    · intro no
      exact ⟨H,hH.1,(args H z).mpr hH.2,fun y => no ((read z).mpr ⟨zr,y⟩)⟩
    · rintro ⟨H',hsub,hval,hread⟩ yes
      exact hread ((agree H H' hH ⟨hsub,(args H' z).mp hval⟩ z zr).mp ((read z).mp yes).2)
  · have row' : GhNormFamilyRow (M:=M) w R f g D r E :=
      ⟨er,fun t tr => (row t tr).trans (exists_congr fun c => by
        constructor
        · rintro ⟨cr,gc,hc⟩
          exact ⟨(read c).mpr ⟨cr,hc⟩,gc⟩
        · rintro ⟨cd,gc⟩
          exact ⟨((read c).mp cd).1,gc,((read c).mp cd).2⟩)⟩
    exact gh_norm_family_coinitial_of_keep Z (r:=r) (E:=E) ⟨rr,row',hit,least⟩

theorem gh_packed_read_of_selected {b : Basis M} {R x f g H : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (ad : AD_d J)
    (xr : M.mem x R) (selected : GhNormSelected Z (b:=b) R x f g H)
    (pass : GhNormCertPassingRow Z b.w R b.T x f g (ghNormExternalEval ghNormActualWindowRead) H) :
    ∃ D, GhNormCanonical Z b.w R b.T x f g D ∧ GhPackedRead R x f g D ghNormFinalValid ghNormFinalEval := by
  let ev := ghNormExternalEval ghNormActualWindowRead
  obtain ⟨A,Q,O,C,lanes,verified⟩ := gh_norm_final_valid_exists Z bs dc idx ad xr selected
  apply gh_packed_read_of_certificates Z ghNormFinalValid ghNormFinalEval
  · exact ⟨C,verified,(gh_norm_packed_passing_iff Z bs.reals idx xr lanes ev).mpr pass⟩
  · intro P P' vp vp' z zr
    obtain ⟨H,A,Q,O,l,sel⟩ := gh_norm_final_valid_sound Z bs dc idx ad xr vp
    obtain ⟨H',A',Q',O',l',sel'⟩ := gh_norm_final_valid_sound Z bs dc idx ad xr vp'
    exact (gh_norm_packed_eval_exact Z bs.reals idx xr zr l ev).trans
      ((gh_norm_selected_all_real_agree Z bs ad idx xr sel sel' z zr).trans
        (gh_norm_packed_eval_exact Z bs.reals idx xr zr l' ev).symm)

variable {w R I x f g E A S U β ζ θ B Y D Good X C F W T : M.Domain}

/-- The original ordinal and the exact strict real comparison both
survive the syntactic reduction. No scales or reflection are used. -/
theorem gh_norm_hard_packed_delta
    (real : Baire_d J w R) (words : Fseq_space_d J w w I) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (ad : AD_d J) (xr : M.mem x R)
    (th : Theta J R θ) (zero : GhNormThetaZero Z R θ)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ) (mn : GhDegreeMinimum Z R I)
    (br : M.MemberSubset B R) (source : Seed (M:=M) B R Y) (gen : ∀ y, La_d Y y) :
    ∃ D Good X C F W T, GhNormCanonical Z w R I x f g D ∧
      GhPackedRead R x f g D ghNormFinalValid ghNormFinalEval ∧
      (∀s, M.mem s Good ↔ ∃E, GhNormKeep Z w R I x f g D s E) ∧
      GhNormPackedRank Z w R f g D Good ζ X C F W T ∧ GhDelta21 R x f g T := by
  obtain ⟨b,_,_,_,chart⟩ := gh_norm_arithmetic_diagram_exists Z real idx
  have ew := chart.omega
  subst w
  have ei : b.T=I := Z.1.eq_of_same_members _ _ (fun s=>(chart.basis.finite s).trans (words s).symm)
  subst I
  obtain ⟨H,selected,pass⟩ :=
    gh_norm_hard_selected_passing Z chart.basis idx xr th zero hard mn br source gen
  obtain ⟨D,canon,read⟩ := gh_packed_read_of_selected Z chart.basis dc idx ad xr selected pass
  obtain ⟨_,_,_,_,_,_,G,X,C,F,W,T,_,_,labels,pack,_⟩ :=
    gh_norm_canonical_fixed_packed Z real ad dc idx words xr mn hard.1 canon
  exact ⟨D,G,X,C,F,W,T,canon,read,labels,pack,
    PackedTree.delta Z real idx words ad dc _ _ read.2 labels pack xr read.1⟩

/-- For any given T, not just a representative of the same length.
The only scale instance used is the positive one at T itself. -/
theorem gh_norm_packed_tree_of_scale
    (real : Baire_d J w R) (words : Fseq_space_d J w w I) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (ad : AD_d J) (xr : M.mem x R) (th : Theta J R θ)
    {valid : Rt_form_m 3} {ev : Rt_form_m 4} (read : GhPackedRead R x f g D valid ev)
    (labels : ∀s, M.mem s Good ↔ ∃E, GhNormKeep Z w R I x f g D s E)
    (pack : GhNormPackedRank Z w R f g D Good ζ X C F W T)
    (scale : GhLocalSigmaScale Z w R x f g) :
    ∃ κ, M.mem κ θ ∧ GhOrdinaryProjection Z w κ T := by
  have low := PackedTree.delta Z real idx words ad dc valid ev read.2 labels pack xr read.1
  obtain ⟨δ,Q,G,ord,pair,sc⟩ := scale T pack.codeSub low.1
  exact gh_semiscale_to_small_tree Z real th (gh_choice_of_dc Z real.1 ⟨x,xr⟩ dc) ord pair sc

#print axioms gh_packed_read_of_selected
#print axioms gh_norm_hard_packed_delta
#print axioms gh_norm_packed_tree_of_scale
end UltimateL.Intro.RankMarker

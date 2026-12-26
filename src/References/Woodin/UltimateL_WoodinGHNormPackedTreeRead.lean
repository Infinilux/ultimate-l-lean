import UltimateL_WoodinGHNormHardFixedPacked
import UltimateL_WoodinGHTraceDualScale
import UltimateL_WoodinGHNormCompareSets

/-! Real syntax for the original comparison, with no ordinal, rank map,
set of good labels or distinguished successful row in the parameter list. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

namespace PackedTree
attribute [local irreducible] ghTablePair gh_real_edge_t gh_rt_decode_m ghNormMainLaneAt ghNormPairAt
variable {k : Nat} {b : Basis M}
variable {R f g H A D Good X C F W T ζ x : M.Domain}

noncomputable def row (ev : Rt_form_m 4) (a : Fin 3 → Fin k) (r : Fin k) : Rt_form_m (k+1) :=
  .existsR (.conj (ghNormPairAt r.succ.succ 1 (a 1).succ.succ (a 2).succ.succ 0)
    (ghNormMainLaneAt ev (Fin.cases 0 (fun i => (a i).succ.succ)) (a 1).succ.succ (a 2).succ.succ))

noncomputable def test (a : Fin 3 → Fin k) : Rt_form_m k :=
  ghNormMainLaneAt (ghTraceReal decode decode_closed) a (a 1) (a 2)

noncomputable def kept (ev : Rt_form_m 4) (a : Fin 3 → Fin k) (r : Fin k)
    (ok : Rt_form_m (k+1)) (ask : Rt_form_m (k+2)) : Rt_form_m k :=
  gh_rt_decode_m (ghNormVirtualPack_t (row ev a r) (a 1) (a 2))
    (.conj (test a) (ghNormMainCheck (test a) ok ask)) id id

section
variable (bs : b.Valid Z R) (idx : Kc_index_d J b.w f g)
    (hr : M.MemberSubset H R) (ar : M.MemberSubset A R)
    (ev : Rt_form_m 4) (read : ∀ z, M.mem z D ↔ M.mem z R ∧ GhNormCertValue R x f g ev H z)
    (a : Fin 3 → Fin k) (v : Fin k → M.Domain)
    (vf : v (a 1)=f) (vg : v (a 2)=g) (vx : v (a 0)=x) (vr : ∀i,M.mem (v i) R)
local_alias "O" => ghNormPackedLanes Z b.w R f g A H

include bs idx hr ar read vf vg vx vr in
theorem row_exact {E : M.Domain} (r : Fin k) (e : GhNormFamilyRow (M:=M) b.w R f g D (v r) E)
    (t : M.Domain) (tr : M.mem t R) :
    M.mem t E ↔ Rt_truth_d O R (row ev a r) (Fin.cases t v) := by
  refine (e.2 t tr).trans (exists_congr fun c => ?_)
  let s : Fin (k+2) → M.Domain := Fin.cases c (Fin.cases t v)
  have eq : s ∘ (Fin.cases 0 (fun i => (a i).succ.succ)) =
      Fin.cases c (fun i : Fin 3 => [x,f,g].get i) :=
    funext (Fin.cases rfl (Fin.cases vx (Fin.cases vf (Fin.cases vg (fun i => i.elim0)))))
  have bit (cr : M.mem c R) :
      Rt_truth_d O R (ghNormPairAt r.succ.succ 1 (a 1).succ.succ (a 2).succ.succ 0) s ∧
        Rt_truth_d O R (ghNormMainLaneAt ev (Fin.cases 0 (fun i => (a i).succ.succ))
          (a 1).succ.succ (a 2).succ.succ) s ↔
      GhCodePair b.w f g (v r) t c ∧ GhNormCertValue R x f g ev H c := by
    have sr : ∀i,M.mem (s i) R := Fin.cases cr (Fin.cases tr vr)
    have j : Kc_index_d J b.w (s (a 1).succ.succ) (s (a 2).succ.succ) := by
      change Kc_index_d J b.w (v (a 1)) (v (a 2))
      rwa [vf,vg]
    have p := gh_norm_pair_at_truth Z (O:=O) bs.reals s r.succ.succ 1 _ _ 0 j sr
    have u := gh_norm_tagged_main_at Z bs.reals idx hr ar (gh_norm_packed_lanes_law Z b.w R f g A H)
      ev (Fin.cases 0 (fun i => (a i).succ.succ)) (a 1).succ.succ (a 2).succ.succ s vf vg (fun _=>sr _)
    rw [eq] at u
    rw [show s (a 1).succ.succ=f from vf,show s (a 2).succ.succ=g from vg] at p
    exact and_congr p u
  constructor
  · rintro ⟨cd,p⟩
    obtain ⟨cr,u⟩ := (read c).mp cd
    exact ⟨cr,(bit cr).mpr ⟨p,u⟩⟩
  · rintro ⟨cr,h⟩
    obtain ⟨p,u⟩ := (bit cr).mp h
    exact ⟨(read c).mpr ⟨cr,u⟩,p⟩

include bs idx ar vf vg vx vr in
theorem test_exact {Y : M.Domain} (yr : M.MemberSubset Y R) :
    Rt_truth_d (ghNormPackedLanes Z b.w R f g A Y) R (test a) v ↔ GhFixedGoal x f g Y R := by
  have e : v ∘ a = fun i => [x,f,g].get i :=
    funext (Fin.cases vx (Fin.cases vf (Fin.cases vg (fun i=>i.elim0))))
  have h := gh_norm_tagged_main_at Z bs.reals idx yr ar (gh_norm_packed_lanes_law Z b.w R f g A Y)
    (ghTraceReal decode decode_closed) a (a 1) (a 2) v vf vg (fun _ => vr _)
  rw [e] at h
  exact h

private theorem packed_signed_total {b : Basis M} {R E Y : M.Domain}
    (bs : b.Valid Z R) (ad : AD_d J) (er : M.MemberSubset E R) (yr : M.MemberSubset Y R) :
    GhSignedReducible Z R b.T E Y ∨ GhSignedReducible Z R b.T Y E := by
  obtain ⟨C,cm⟩ := cm_exists_l K R E
  rcases unary_wadge_semilinearity_of_ad Z bs.reals ad E Y C er yr cm with ye | cy
  · exact .inr ((gh_signed_iff_either_reduces Z bs.reals bs.finite yr).mpr (.inl ye))
  · obtain ⟨h,cont,read⟩ := cy
    refine .inl ((gh_signed_iff_either_reduces Z bs.reals bs.finite er).mpr (.inr ⟨h,cont,?_⟩))
    intro x xr y yr xy
    exact ⟨fun xe yy => ((cm x).mp ((read x xr y yr xy).mpr yy)).2 xe,
      fun ny => Classical.byContradiction (fun nx =>
        ny ((read x xr y yr xy).mp ((cm x).mpr ⟨xr,nx⟩)))⟩

variable (ad : AD_d J) {ok : Rt_form_m (k+1)} {ask : Rt_form_m (k+2)}
    (parser : GhNormConeTemplate (b:=b) R f g (ghNormPackedLanes Z b.w R f g A) v ok ask)
    (labels : ∀s, M.mem s Good ↔ ∃E, GhNormKeep Z b.w R b.T x f g D s E)

include bs idx hr ar read vf vg vx vr ad parser labels in
theorem kept_exact (r : Fin k) :
    Rt_truth_d O R (kept ev a r ok ask) v ↔ M.mem (v r) Good := by
  obtain ⟨E,e,uniq⟩ := gh_norm_family_row_exists_unique Z b.w R f g D (v r)
  have val := gh_norm_virtual_pack_exact Z bs.reals idx ar hr e.1 (a 1) (a 2) v vf vg vr
    (row ev a r) (row_exact Z bs idx hr ar ev read a v vf vg vx vr r e)
  have dec := gh_rt_decode_truth (ghNormVirtualPack_t (row ev a r) (a 1) (a 2))
    (.conj (test a) (ghNormMainCheck (test a) ok ask)) id id v val vr
  have goal {Y : M.Domain} (y : M.MemberSubset Y R) := test_exact Z bs idx ar a v vf vg vx vr y
  rw [show v ∘ id = v from rfl] at dec
  simp only [Rt_truth_d] at dec
  unfold kept
  rw [dec, goal e.1, gh_norm_main_check_exact Z bs idx parser e.1 vr (test a), labels]
  constructor
  · rintro ⟨yes,m⟩
    refine ⟨E,vr r,e,yes,?_⟩
    intro B br hit
    rcases packed_signed_total Z bs ad e.1 br with right|left
    · exact right
    · exact m B ((goal br).mpr hit) left
  · rintro ⟨F,_,ef,hit,least⟩
    have ef' := uniq F ef
    subst F
    refine ⟨hit,?_⟩
    intro Y yt ye
    obtain ⟨_,h⟩ := gh_norm_signed_code_cell_complete Z bs idx ye
    have yr := gh_norm_signed_cell_subset h
    exact least Y yr ((goal yr).mp yt)

noncomputable def rawColumn (rr : Rt_form_m (k+1)) (s p q : Fin k) : Rt_form_m (k+1) :=
  .existsR (.existsR (.conj (ghNormPairAt 2 p.succ.succ.succ p.succ.succ.succ q.succ.succ.succ 1)
    (.conj (ghNormPairAt 1 s.succ.succ.succ p.succ.succ.succ q.succ.succ.succ 0)
      (ghNormRtRename (Fin.cases 0 (fun i => i.succ.succ.succ)) rr))))

noncomputable def col (ev : Rt_form_m 4) (a : Fin 3 → Fin k) (r s : Fin k)
    (ok : Rt_form_m (k+1)) (ask : Rt_form_m (k+2)) : Rt_form_m (k+1) :=
  .conj (ghNormRtRename Fin.succ (kept ev a r ok ask)) (rawColumn (row ev a r) s (a 1) (a 2))

include bs idx hr ar read vf vg vx vr in
theorem raw_exact {E : M.Domain} (r s : Fin k) (e : GhNormFamilyRow (M:=M) b.w R f g D (v r) E)
    (t : M.Domain) (tr : M.mem t R) :
    Rt_truth_d O R (rawColumn (row ev a r) s (a 1) (a 2)) (Fin.cases t v) ↔
      GhNormColumnBit (M:=M) b.w R f g E (v s) t := by
  refine exists_congr fun y => and_congr_right fun yr =>
    exists_congr fun c => and_congr_right fun cr => ?_
  let z : Fin (k+3) → M.Domain := Fin.cases c (Fin.cases y (Fin.cases t v))
  let p := (a 1).succ.succ.succ
  let q := (a 2).succ.succ.succ
  have zr : ∀i,M.mem (z i) R := Fin.cases cr (Fin.cases yr (Fin.cases tr vr))
  have zf : z p = f := vf
  have zg : z q = g := vg
  have j : Kc_index_d J b.w (z p) (z q) := by rwa [zf,zg]
  have u := gh_norm_pair_at_truth Z (O:=O) bs.reals z 2 p p q 1 j zr
  have d := gh_norm_pair_at_truth Z (O:=O) bs.reals z 1 s.succ.succ.succ p q 0 j zr
  rw [zf,zg] at u d
  let h : Fin (k+1) → Fin (k+3) := Fin.cases 0 fun i => i.succ.succ.succ
  have ee : z ∘ h = Fin.cases c v := funext (Fin.cases rfl (fun _ => rfl))
  have rr := gh_norm_rt_rename O R (row ev a r) h z
  rw [ee] at rr
  exact and_congr u (and_congr d (rr.trans (row_exact Z bs idx hr ar ev read a v vf vg vx vr r e c cr).symm))


include bs idx hr ar read vf vg vx vr ad parser labels in
theorem col_exact {B : M.Domain} (r s u : Fin k)
    (pair : GhCodePair b.w f g (v r) (v s) (v u))
    (h : GhNormPackedColumn (M:=M) b.w R f g D Good (v u) B) :
    M.MemberSubset B R ∧ ∀t, M.mem t R → (M.mem t B ↔
      Rt_truth_d O R (col ev a r s ok ask) (Fin.cases t v)) := by
  obtain ⟨r',rr,s',sr,p,alt⟩ := h
  have rf z (zr : M.mem z R) := fn0_of_function_l K ((bs.reals.2 z).mp zr)
  obtain ⟨er,es⟩ := gh_codePair_inj Z idx (rf r' rr) (rf s' sr) (rf _ (vr r)) (rf _ (vr s)) p pair
  subst r' s'
  have keep (t : M.Domain) :
      Rt_truth_d O R (ghNormRtRename Fin.succ (kept ev a r ok ask)) (Fin.cases t v) ↔ M.mem (v r) Good :=
    (gh_norm_rt_rename O R _ _ _).trans (kept_exact Z bs idx hr ar ev read a v vf vg vx vr ad parser labels r)
  rcases alt with ⟨yes,E,e,bit⟩ | ⟨no,empty⟩
  · refine ⟨fun t tb => ((bit t).mp tb).1,fun t tr => ?_⟩
    exact (bit t).trans (and_congr (iff_of_true tr ((keep t).mpr yes))
      (raw_exact Z bs idx hr ar ev read a v vf vg vx vr r s e t tr).symm)
  · exact ⟨fun t tb => (empty t tb).elim,fun t _ => iff_of_false (empty t) (fun h => no ((keep t).mp h.1))⟩


noncomputable def strict (ev : Rt_form_m 4) (a : Fin 3 → Fin k) (r s r' s' : Fin k)
    (ok : Rt_form_m (k+1)) (ask : Rt_form_m (k+2)) : Rt_form_m k :=
  let l := col ev a r s ok ask
  let h := col ev a r' s' ok ask
  .conj (ghNormCompareSets_t l h (a 1) (a 2) ok ask)
    (.neg (ghNormCompareSets_t h l (a 1) (a 2) ok ask))

include bs idx hr ar read vf vg vx vr ad parser labels in
theorem strict_exact (pack : GhNormPackedRank Z b.w R f g D Good ζ X C F W T)
    (r s r' s' u u' c : Fin k)
    (l : GhCodePair b.w f g (v r) (v s) (v u))
    (h : GhCodePair b.w f g (v r') (v s') (v u'))
    (code : GhCodePair b.w f g (v u) (v u') (v c)) :
    Rt_truth_d O R (strict ev a r s r' s' ok ask) v ↔ M.mem (v c) T := by
  obtain ⟨B,_,ub⟩ := pack.columns.2.2 (v u) (vr u)
  obtain ⟨B',_,ub'⟩ := pack.columns.2.2 (v u') (vr u')
  obtain ⟨br,left⟩ := col_exact Z bs idx hr ar ev read a v vf vg vx vr ad parser labels r s u l
    ((pack.columnRead _ _).mp ub).2
  obtain ⟨br',right⟩ := col_exact Z bs idx hr ar ev read a v vf vg vx vr ad parser labels r' s' u' h
    ((pack.columnRead _ _).mp ub').2
  have p := (gh_norm_signed_compare_exact Z bs idx hr ar br br' (a 1) (a 2) v vf vg vr parser
    _ _ left right).trans (gh_signed_iff_either_reduces Z bs.reals bs.finite br)
  have q := (gh_norm_signed_compare_exact Z bs idx hr ar br' br (a 1) (a 2) v vf vg vr parser
    _ _ right left).trans (gh_signed_iff_either_reduces Z bs.reals bs.finite br')
  have t := (pack.code _ _ _ (vr u) (vr u') code).trans (pack.signed _ _ _ _ ub ub')
  simp only [strict,Rt_truth_d]
  exact (and_congr p (not_congr q)).trans t.symm

end
end PackedTree
#print axioms PackedTree.strict_exact
end UltimateL.Intro.RankMarker

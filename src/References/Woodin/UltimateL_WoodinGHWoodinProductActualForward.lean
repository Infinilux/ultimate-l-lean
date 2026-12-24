import UltimateL_WoodinGHWoodinProductFixedFactor
import UltimateL_WoodinGHWoodinProductFactorMarked

/-! # Woodin 1.63, the complete forward implication (5.1) → (5.2)

This uses the fixed underlying chart and the prescribed seven original
sections of the reverse and Boolean-value arguments. Neither a quotient
factor, a collapse generic nor the first-stage forcing assertion is an
input. Only the ambient model is externally countable here. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax BooleanZF FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF) {D U F P w R S c f g : M.Domain}
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000
set_option maxRecDepth 3500

theorem actual_forward (real : Baire_d J w R) (dc : Dc_d J w) (space : Fseq_space_d J w w S)
    (params : Fn0_d D P F) (u : Maximal_d (ℳ:=M) D U) (cc : Cc_d w D U)
    (B O z L C W A s a b d : Section D F)
    (os : ∀ i : Index D, Ob_d (param params i) i.val)
    (chart : ∀ i : Index D, GhWideFibre Z w S (param params i) i.val (val B i) (val O i) (val z i) (val L i) (val C i))
    (wr : ∀ i : Index D, val W i=w) (ar : ∀ i : Index D, val A i=S) (sr : ∀ i : Index D, val s i=c)
    (fr : ∀ i : Index D, val a i=f) (gr : ∀ i : Index D, val b i=g)
    (cap : GhWideCapacity (ZFC.models_zf_l (model_zfc Z params u)) (germ u.1 W) (germ u.1 B) (germ u.1 d))
    (idx : Kc_index_d J w f g) (fine : ∀ x, M.mem x R → Large D U (fun i => M.mem x i.val))
    (count : ∃ e : Nat → M.Domain, Function.Surjective e) {x : M.Domain} (xr : M.mem x R)
    (yes : GhWideProjection Z w R S c f g x) :
    ∃ T, (∀ (i : Index D) q, Rd_entry_d i.val q T ↔ M.mem x i.val ∧ M.mem q (val B i) ∧ GhWideAt Z w S (val L i) q x) ∧
      MarkedTruth (ZFC.models_zf_l (model_zfc Z params u)) (germ u.1 B) (germ u.1 O) (germ u.1 z) (point u.1 T)
        (ghWoodinMarkedCollapseFormula ghWoodinProjectionFormula) (fun j => germ u.1 ([W,A,C,s,a,b,d].get j)) := by
  let H := model Z u.1 F
  let V := ZFC.models_zf_l (model_zfc Z params u)
  let e := fullMap Z real.1 dc params u cc
  let I := kp_pair_l (ZF.modelsKP V)
  obtain ⟨y,t,yr,tr,pair,hit⟩ := yes
  have fx := fn0_of_function_l K ((real.2 x).mp xr)
  have fy := fn0_of_function_l K ((real.2 y).mp yr)
  have row (i : Index D) := gh_wide_fibre_sound Z real.1 space (gh_wide_fseq_hod Z real.1 space (param params i))
    (os i) (B:=atRow Z params i B) (O:=atRow Z params i O) (z:=atRow Z params i z)
    (L:=atRow Z params i L) (C:=atRow Z params i C) (chart i)
  have ba := cba Z params u B O z ⟨D,u.1.2.1,fun i _ => (row i).1⟩
  have ord := cond_order_l H V.1 (KP.exists_pair (ZF.modelsKP V)) ba.toBoolean_d
  have somePoint (r : M.Domain) (rr : M.mem r R) : ∃ T,
      (∀ (i : Index D) q, Rd_entry_d i.val q T ↔ M.mem r i.val ∧ M.mem q (val B i) ∧ GhWideAt Z w S (val L i) q r) ∧
      Generic_d H (germ u.1 B) (germ u.1 O) (germ u.1 z) (point u.1 T) := by
    obtain ⟨T,_,rd⟩ := gh_wide_internal_point_relation Z w S B L r
    refine ⟨T,rd,point_generic Z params u B O z T (large_mono (fine r rr) fun i h => ?_)⟩
    have eq : (fun q : (hb_model_l Z (param params i)).Domain =>
      (hb_model_l Z (param params i)).mem q (atRow Z params i B) ∧ GhWideAt Z w S (val L i) q.val r)
      = fun q => Rd_entry_d i.val q.val T := funext fun q => propext ((rd i q.val).trans (and_iff_right h)).symm
    exact eq ▸ (row i).2.2 r h
  obtain ⟨T,rd,gen⟩ := somePoint x xr
  obtain ⟨T',rd',gen'⟩ := somePoint t tr
  have wh := native_omega Z real.1 params u W wr
  obtain ⟨uc,m,md,mBig⟩ := gh_wide_capacity_above V wh cap
  obtain ⟨_,lm⟩ := mBig
  obtain ⟨_,incl⟩ := ZF.exists_inclusionInjection V I (uc.1.1.transitive m md)
  have fact := fixed_factor Z real.1 dc params u cc space B O z L C chart os ba idx fx fy pair
    (fine x xr) (fine t tr) rd rd' gen gen' _ (ZF.exists_compositionInjection V I lm incl)
  have wEq : e.map (germ u.1 W)=w := (image_omega_kp_l e.map e.inj e.full V K wh).eq_l Z.1 real.1
  have sEq := (rigid_words Z real.1 dc params u cc space W A wr ar).2
  have fEq : e.map (germ u.1 a)=f := (constant_real Z real.1 dc params u cc idx.fst
    ((constant_value_iff Z real.1 dc params u cc).mpr ⟨a,fr,rfl⟩)).symm
  have gEq : e.map (germ u.1 b)=g := (constant_real Z real.1 dc params u cc idx.snd
    ((constant_value_iff Z real.1 dc params u cc).mpr ⟨b,gr,rfl⟩)).symm
  have valid : GhWideCode Z w S c := by
    obtain ⟨k,h,ko,fs,τ,r,l,p,pk,tree,_⟩ := hit
    exact ⟨k,h,ko,fs,τ,r,l,p,pk,tree⟩
  have allValid : Large D U (fun i => GhWideCode Z w S (val s i)) :=
    ⟨D,u.1.2.1,fun i _ => by change GhWideCode Z w S (val s i); rw [sr]; exact valid⟩
  have read := (external_wide_read Z real.1 dc params u cc space W A s wr ar allValid pair.1).mpr
    ⟨D,u.1.2.1,fun i _ => by change GhWideCodeRead Z w S (val s i) t; rw [sr]; exact hit⟩
  have fns (i : Index D) := fn0_of_function_l K (row i).2.1
  have decode (G) (sub) (ag) := by
    have h := native_recovery Z real.1 dc params u cc space B L C (fun i => (chart i).1)
      (fun i => (chart i).2.1) fns (fun i => (chart i).2.2.2.2.2) W A wr ar fx (fine x xr) rd (G:=G) sub ag
    exact gh_prefix_decode_points Z real.1 space h.cylinders fx h.prefixRead
  have onto (o : M.Domain) (oo : M.IsOrdinal o) : ∃ l, e.map l=o := by
    obtain ⟨l,_,ol⟩ := full_ordinals Z real.1 dc params u cc o oo
    exact ⟨l,ol⟩
  have force := @factored_marked M H Z (model_zfc Z params u) e onto count (germ u.1 W) (germ u.1 A)
    (germ u.1 B) (germ u.1 O) (germ u.1 z) (germ u.1 C) (germ u.1 s) (germ u.1 a) (germ u.1 b) (germ u.1 d)
    x y t (point u.1 T) wh
  change e.map (germ u.1 A)=S at sEq
  rw [wEq,sEq,fEq,gEq] at force
  have out := force idx fx fy pair read cap ord fact decode
  refine ⟨T,rd,?_⟩
  have pars : (fun j : Fin 7 => germ u.1 ([W,A,C,s,a,b,d].get j)) =
      (fun j => [germ u.1 W,germ u.1 A,germ u.1 C,germ u.1 s,germ u.1 a,germ u.1 b,germ u.1 d].get j) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))))))
  rw [pars]
  exact out

#print axioms actual_forward
end UltimateL.Intro.RankMarker.WoodinProduct.Hod

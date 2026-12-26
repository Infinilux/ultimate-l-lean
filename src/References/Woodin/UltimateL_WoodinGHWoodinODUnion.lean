import UltimateL_WoodinGHWoodinFibreChart
import UltimateL_WoodinGHWoodinLocalParameters
import UltimateL_WoodinGHWoodinGenericJoin

/-! # OD-indexed unions of strong HOD codes on all the ambient reals

The family of *actual outer sets* need only be OD(p), not hereditary
OD(p), nor need a sequence of their codes be in HOD(p). Select the
family of simultaneous real-trace labels by native Separation and apply
genuine ground genericity at each real. This is the uniform infinitary
operation needed by the projected dense-family argument in 1.58. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive BooleanZF
open UltimateL.Sealing WoodinProduct.Hod
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

theorem gh_woodin_baire_od {w R : M.Domain} (real : Baire_d J w R) (p : M.Domain) : Ob_d p R := by
  let φ : UnarySchema 1 := ⟨closedₛ baire_m (𝒞:=kpair_convention_l) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => w,fun _ => p⟩
  apply ob_closed_l Z p φ ρ (fun _ => ob_ordinal_l Z p (real.1.isOrdinal K))
  intro X
  have law : φ.denote ρ X ↔ Baire_d J w X := (baire_sat_l J Z.1 (ρ.push X) (.bound 1) .newest)
  exact law.trans ⟨fun h => Z.1.eq_of_same_members _ _ fun x => (h.2 x).trans (real.2 x).symm,
    fun eq => eq.symm ▸ real⟩

set_predicate GhWoodinUnionMenu / ghWoodinUnionMenu_m (w R S B L T A) in M using Z, K, Z.1, J :=
  ⟪∀ q, q∈A ↔ q∈B ∧ ∃ Y∈T, ∀ x∈R, x∈Y ↔ GhWideAt(w,S,L,q,x)⟫

theorem gh_woodin_od_union {w R S p T : M.Domain} (real : Baire_d J w R) (words : Fseq_space_d J w w S)
    (family : Ob_d p T)
    (codes : ∀ Y, M.mem Y T → ∃ c, Hb_d p c ∧ GhWideCode Z w S c ∧
      ∀ x, M.mem x R → (M.mem x Y ↔ GhWideCodeRead Z w S c x)) :
    ∃ d, Hb_d p d ∧ GhWideCode Z w S d ∧ ∀ x, M.mem x R → (GhWideCodeRead Z w S d x ↔ ∃ Y,M.mem Y T ∧ M.mem x Y) := by
  let N := hb_model_l Z p
  let W := hb_model_zf_l Z p
  have hs := gh_wide_fseq_hod Z real.1 words p
  have oR := gh_woodin_baire_od Z real p
  obtain ⟨B,O,z,L,C,fib,ba,_,point⟩ := gh_wide_fibre_exists Z real.1 words hs oR
  let B' := B.val
  let L' := L.val
  obtainₛ A,ar := ⟪q ∈ B' | ∃ Y∈T, ∀ x∈R, x∈Y ↔ GhWideAt(w,S,L',q,x)⟫ using J
  have law : GhWoodinUnionMenu Z w R S B' L' T A := ar
  let φ : UnarySchema 6 := ⟨closedₛ ghWoodinUnionMenu_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest⟩
  let ρ : Env M 6 := ⟨fun i => [w,R,S,B',L',T].get i,fun _ => p⟩
  have oa : Ob_d p A := by
    apply ob_closed_l Z p φ ρ (Fin.cases (ob_ordinal_l Z p (real.1.isOrdinal K)) (Fin.cases oR
      (Fin.cases (oa_bracket_l.mp (ha_oa_l hs)) (Fin.cases (oa_bracket_l.mp (ha_oa_l B.property))
        (Fin.cases (oa_bracket_l.mp (ha_oa_l L.property)) (Fin.cases family (fun i => i.elim0)))))))
    intro a
    have eq : φ.denote ρ a ↔ GhWoodinUnionMenu Z w R S B' L' T a := by
      simp only [φ,schema_eval,ghWoodinUnionMenu_sat_l Z]
      rfl
    exact eq.trans ⟨fun h => Z.1.eq_of_same_members _ _ fun q => (h q).trans (law q).symm,fun e => e.symm ▸ law⟩
  have sub : M.MemberSubset A B' := fun a h => ((ar a).mp h).1
  let A' : N.Domain := ⟨A,ha_of_members_l Z (oa_bracket_l.mpr oa) (fun a h => ha_trans_l B.property (sub a h))⟩
  have sub' : N.MemberSubset A' B := fun a h => sub a.val h
  obtain ⟨b,sup⟩ := ba.sup A' sub'
  obtain ⟨_,d,_,_,hd,valid,_,dc⟩ := gh_wide_label_read Z fib.1 fib.2.1 (q:=b.val) sup.1
  refine ⟨d,hd,valid,fun x xr => ?_⟩
  have test := generic_join W ba sub' sup (point x xr)
  constructor
  · intro hit
    obtain ⟨a,aa,_,yes⟩ := test.mp ⟨sup.1,(dc x).mpr hit⟩
    obtain ⟨_,Y,YT,tr⟩ := (ar a.val).mp aa
    exact ⟨Y,YT,(tr x xr).mpr yes⟩
  · rintro ⟨Y,YT,xY⟩
    obtain ⟨c,hc,cv,cr⟩ := codes Y YT
    obtain ⟨q,qb,qr⟩ := gh_wide_class_of_valid_code Z fib.1 fib.2.1 hc cv
    let a : N.Domain := ⟨q,ha_trans_l B.property qb⟩
    have aa : N.mem a A' := (ar q).mpr ⟨qb,Y,YT,fun r rr => (cr r rr).trans (qr r rr).symm⟩
    exact (dc x).mp (test.mpr ⟨a,aa,qb,(qr x xr).mpr ((cr x xr).mp xY)⟩).2

#print axioms gh_woodin_baire_od
#print axioms gh_woodin_od_union
end UltimateL.Intro.RankMarker

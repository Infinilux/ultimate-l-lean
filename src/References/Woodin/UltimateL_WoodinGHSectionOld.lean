import UltimateL_WoodinGHHoldRivalNewMember

/-! A section defined over an echo by parameters in the image.
Correctness of its local definition is required only on the relevant
cut. No uniqueness and no absoluteness of the local formula are needed. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable {N W' Sx Sy Hy Hx θ I cy cx : M.Domain}

def GhSectionOld (Y N h W : M.Domain) (test : M.Domain → Prop) : Prop :=
  ∃ (p : Nonempty {t // M.mem t Y}) (s : Nonempty {t // M.mem t N})
    (n : Nat) (φ : Formula 1 (n+1)), φ.FreeClosed ∧
    ∃ (η : Env (rt_model_l Y p) n) (ρ : Env (rt_model_l N s) n),
    (∀ i, Rd_entry_d (η.bound i).val (ρ.bound i).val h) ∧
    ∀ t : (rt_model_l N s).Domain, M.mem t.val W →
      (Formula.satisfies (ρ.push t) φ ↔ test t.val)

private def sectionShift {n : Nat} : Fin (n+1) → Fin (n+2) :=
  Fin.cases 0 (fun i => i.succ.succ)

private theorem sectionShift_read {L : Structure.{0}} {n : Nat} (η : Env L n)
    (U t : L.Domain) (φ : Formula 1 (n+1)) :
    Formula.satisfies ((η.push U).push t) (φ.rename sectionShift) ↔
      Formula.satisfies (η.push t) φ := by
  rw [Formula.satisfies_rename]
  have eq : Env.reindex ((η.push U).push t) sectionShift = η.push t := by
    change (⟨_,_⟩ : Env L (n+1)) = ⟨_,_⟩
    apply congrArg (fun b => (⟨b,η.free⟩ : Env L (n+1)))
    exact funext (Fin.cases rfl (fun _ => rfl))
  rw [eq]

include hw in
set_option maxHeartbeats 3000000 in
/-- Guard the existential by the image of the old rank. An image
representative therefore comes from U, even if the formula is only
correct on W intersected with N. -/
theorem gh_section_representative (map : GhHullMap Z w N C Y h)
    (uw : Rd_entry_d U W' h) (meet : ∀ t, M.mem t W' ↔ M.mem t W ∧ M.mem t N)
    {test : M.Domain → Prop} (old : GhSectionOld (M:=M) Y N h W test)
    (vn : M.mem v N) (vw : M.mem v W) (hit : test v) :
    ∃ u t, M.mem u U ∧ Rd_entry_d u t h ∧ M.mem t W ∧ M.mem t N ∧ test t := by
  obtain ⟨p,s,n,φ,cl,η,ρ,args,read⟩ := old
  have fn := (gh_echo_elem_inj Z (show GhEchoElem Z w Y N h from map.2.2.2.2)).1
  let A : (rt_model_l Y p).Domain := ⟨U,fn.input_mem_of_pairMember uw⟩
  let B : (rt_model_l N s).Domain := ⟨W',fn.output_mem_of_pairMember uw⟩
  let ψ : Formula 1 (n+2) := .conj (.mem .newest (.bound 1)) (φ.rename sectionShift)
  have closed : ψ.FreeClosed := ⟨⟨rfl,rfl⟩,(Definitional.Formula.freeClosed_rename ..).mpr cl⟩
  have law := gh_hull_agree Z hw map p s (.existsE ψ) closed (η.push A) (ρ.push B)
    (Fin.cases uw args)
  rw [Formula.satisfies_exists_iff,Formula.satisfies_exists_iff] at law
  let z : (rt_model_l N s).Domain := ⟨v,vn⟩
  obtain ⟨u,ok⟩ := law.mpr ⟨z,(Formula.satisfies_conj_iff ..).mpr
    ⟨(Formula.satisfies_mem_iff ..).mpr ((meet v).mpr ⟨vw,vn⟩),
      (sectionShift_read ρ B z φ).mpr ((read z vw).mpr hit)⟩⟩
  obtain ⟨t,tn,ut⟩ := fn.2.2 u.val u.property
  let b : (rt_model_l N s).Domain := ⟨t,tn⟩
  have up := gh_hull_agree Z hw map p s ψ closed ((η.push A).push u) ((ρ.push B).push b)
    (Fin.cases ut (Fin.cases uw args))
  obtain ⟨mem,yes⟩ := (Formula.satisfies_conj_iff ..).mp (up.mp ok)
  have tw := ((meet t).mp ((Formula.satisfies_mem_iff ..).mp mem)).1
  exact ⟨u.val,t,(Formula.satisfies_mem_iff ..).mp ((Formula.satisfies_conj_iff ..).mp ok).1,
    ut,tw,tn,(read b tw).mp ((sectionShift_read ρ B b φ).mp yes)⟩

#print axioms gh_section_representative
end UltimateL.Intro.RankMarker

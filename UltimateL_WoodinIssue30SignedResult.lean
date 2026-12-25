import UltimateL_WoodinIssue30SmallSurvival
/-!
# A finite reflected row at one collapse already suffices

The single signed formula may be retargeted to a new query. The bit
is recomputed on the same bound set. No correctness or uniqueness
predicate has been assumed at the two small extensions.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric Window
namespace SmallStep
variable {X₀ B S : M.Domain} {H : M.Domain → Prop}
local_alias "T" => extension_l M Z B S B H
variable (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ) (wl : M.mem w Λ)
  (cof : Unbounded C Λ) (ψ : Rt_form_m 4)
  (L : Levy Z w Λ X₀ B S) (orig : Generic_d M B S B H)
  (j : M.Domain → T.Domain) (ground : ∀ z, Gval_d M B S B H z (j z))
  (U : T.Domain) (origR : ReadsStar C w Λ B S H U)
  (a : Packet M) (real : Fn0_d (M:=M) w w a.y)

variable (l : List Request) (works : ∀ A : Diagram, Admits A l → Input ψ A → FiniteShell.Output ψ A)

def Signal (w Λ B S : M.Domain) (ψ : Rt_form_m 4) (l : List Request) (a : Packet M) : Prop :=
  ∃ H, Generic_d M B S B H ∧
    ∃ (j : M.Domain → (extension_l M Z B S B H).Domain), ∃ U b,
      (∀ x, Gval_d M B S B H x (j x)) ∧ ReadsStar C w Λ B S H U ∧
      Formula.satisfies ((a.map j).row (j w) U) (ask ψ l b)

include hw lim wl cof L orig ground origR real works in
set_option maxHeartbeats 4200000 in
theorem signed_result (b : Bool)
    (left : Formula.satisfies ((a.map j).row (j w) U) (ask ψ l b)) :
    a.issued Z ψ ∧ (a.read Z ψ ↔ b = true) := by
  obtain ⟨pack,F,q,align,A,P,R,po,ro,low⟩ := packet_ground C hw lim wl cof ψ L a
  have u := cofinal_of_woodins C cof
  obtain ⟨nw,ol,cl⟩ := F.facts C hw lim.1 u
  let zW := ZFC.models_zf_l F.cw
  let zN := ZFC.models_zf_l F.cn
  have rq : Fn0_d (M:=F.W) F.n F.n q.y := by
    apply (q.real_elem zW zN F.ground F.n).mpr
    rw [F.omega,align]
    exact (a.real_elem Z zN F.diag w).mp real
  obtain ⟨gen,e,V,base,read,id⟩ := F.realize nw ol cl low
  obtain ⟨i,under⟩ := Classical.axiomOfChoice (gval_exists_l zW gen)
  have ze := preserves_zf_l (Levy.poset zW low) zW gen
  have right := (F.transfer_packet ψ q C hw lim.1 u L orig po ro low a align
    j ground i under U V origR read l b).mp left
  obtain ⟨issued,out⟩ := F.compare_signed ψ q ze nw rq e i V
    (fun c => base c _ (under c)) id l works b right
  have one := (q.issued_elem ψ zW zN F.ground).mp issued
  have two := (q.read_elem ψ zW zN F.ground).symm.trans out
  rw [align] at one two
  exact ⟨(a.issued_elem ψ Z zN F.diag).mpr one,(a.read_elem ψ Z zN F.diag).trans two⟩


theorem retarget {y : M.Domain} (h : Signal C w Λ B S ψ l a) :
    Signal C w Λ B S ψ l {a with y := y} := by
  classical
  obtain ⟨G,gen,i,X,b,check,read,sat⟩ := h
  obtain ⟨words,success,layer,_⟩ := (ask_sat ψ l b _).mp sat
  let t := decide ((extension_l M Z B S B G).mem (i y) success)
  refine ⟨G,gen,i,X,t,check,read,(ask_sat ψ l t _).mpr ⟨words,success,?_,?_⟩⟩
  · exact layer
  · exact decide_eq_true_iff.symm

include hw lim cof L orig ground origR in
theorem at_generic (h : Signal C w Λ B S ψ l a) :
    ∃ b, Formula.satisfies ((a.map j).row (j w) U) (ask ψ l b) := by
  obtain ⟨G,gen,i,X,b,check,read,sat⟩ := h
  refine ⟨b,(fixed_truth C L hw lim.1 (cofinal_of_woodins C cof) gen orig
    (ask ψ l b) (ask_closed ψ l b) _ _ ?_).mp sat⟩
  exact Fin.cases (.inr ⟨w,check _,ground _⟩)
    (Fin.cases (.inr ⟨a.tree,check _,ground _⟩)
    (Fin.cases (.inl ⟨read,origR⟩) (Fin.cases (.inr ⟨a.p,check _,ground _⟩)
    (Fin.cases (.inr ⟨a.x,check _,ground _⟩) (Fin.cases (.inr ⟨a.f,check _,ground _⟩)
    (Fin.cases (.inr ⟨a.g,check _,ground _⟩) (Fin.cases (.inr ⟨a.β,check _,ground _⟩)
    (Fin.cases (.inr ⟨a.y,check _,ground _⟩) (fun t => t.elim0)))))))))

#print axioms signed_result
#print axioms retarget
#print axioms at_generic
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66

import UltimateL_WoodinIssue30SignedResult
/-!
# The same signed question before and after a prescribed small extension

The sign is obtained once. The two applications of signed_result
therefore compute the same bit; they need not choose the same auxiliary
shell or have the same first successful ordinal.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
open OrdinaryTailProof
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric
variable {w κ α Ω A P R K Q S B V X T b : M.Domain}
  {g : M.Domain → Prop}
local_alias "L" => extension_l M Z X T X g
variable {μ δ : M.Domain}
  (O : Cond_order_d M X T X) (gen : Generic_d M X T X g)
   (j : FullMap M L) (own : ∀ x, Gval_d M X T X g x (j.map x))
local_alias "W₀" => preserves_zf_l O Z gen
local_alias "D₀" => preserves_zfc_l O C gen
local_alias "J" => kp_pair_l (ZF.modelsKP W₀)
open Window
variable (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Ω) (wl : M.mem w Ω)
  (cof : Unbounded C Ω) (mo : M.mem μ Ω) (size : M.CardinalLessOrEqual I X μ)
  (count : ∃ e : Nat → M.Domain, Function.Surjective e) (high : Levy Z w Ω K Q S)
  (ψ : Rt_form_m 4) (l : List Request) (a : Packet M)
  (works : ∀ A : Diagram, Admits A l → Input ψ A → FiniteShell.Output ψ A)
  (start : Signal C w Ω Q S ψ l a)

include hw lim cof mo size count high own start in
set_option maxHeartbeats 2300000 in
theorem shift :
    ∃ H G, Generic_d M Q S Q H ∧ Generic_d L (j.map Q) (j.map S) (j.map Q) G ∧
      let E := extension_l M Z Q S Q H
      let F := extension_l L W₀ (j.map Q) (j.map S) (j.map Q) G
      ∃ (i : FullMap M E) (k : FullMap L F) (U : E.Domain) (V : F.Domain) (b : Bool),
        (∀ c, Gval_d M Q S Q H c (i.map c)) ∧
        (∀ c, Gval_d L (j.map Q) (j.map S) (j.map Q) G c (k.map c)) ∧
        ReadsStar C w Ω Q S H U ∧
        ReadsStar D₀ (j.map w) (j.map Ω) (j.map Q) (j.map S) G V ∧
        Formula.satisfies ((a.map i.map).row (i.map w) U) (ask ψ l b) ∧
        Formula.satisfies (((a.map j.map).map k.map).row (k.map (j.map w)) V) (ask ψ l b) := by
  obtain ⟨H,G,gh,gg,i,r,e,U,gi,gr,onto,eq,one,two⟩ :=
    absorb_at_limit C O gen j own hw lim cof mo size count high
  obtain ⟨b,h⟩ := at_generic C hw lim cof ψ high gh i.map gi U one a l start
  refine ⟨H,G,gh,gg,i,r,U,e.map U,b,gi,gr,one,two,h,?_⟩
  have pass := (formula_image_l e.map onto (fun _ _ => e.mem.symm) _
    ((a.map i.map).row (i.map w) U)).mp h
  have co : e.map ∘ i.map = r.map ∘ j.map := funext eq
  rw [Packet.image_row,Packet.comp,co,show e.map (i.map w) = r.map (j.map w) from eq w] at pass
  exact pass

include hw lim cof mo size count high own start in
theorem retain :
    Signal D₀ (j.map w) (j.map Ω) (j.map Q) (j.map S) ψ l (a.map j.map) := by
  obtain ⟨_,G,_,gg,_,r,_,V,b,_,gr,_,two,_,right⟩ :=
    shift C O gen j own hw lim cof mo size count high ψ l a start
  exact ⟨G,gg,r.map,V,b,gr,two,right⟩

include hw lim wl cof mo size count high own start works in
set_option maxHeartbeats 2150000 in
theorem unchanged (real : Fn0_d (M:=M) w w a.y) :
    a.read Z ψ ↔ (a.map j.map).read W₀ ψ := by
  obtain ⟨H,G,gh,gg,i,r,U,V,b,gi,gr,one,two,left,right⟩ :=
    shift C O gen j own hw lim cof mo size count high ψ l a start
  have nw := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP W₀) hw
  have nl := (image_limit_kp_iff_l j.map j.inj j.full k (ZF.modelsKP W₀)).mp lim
  have nc := survives_limit C O gen j own hw lim.1 cof mo size
  have nh := levy_image Z W₀ j hw high
  have nr : Fn0_d (M:=L) (j.map w) (j.map w) (a.map j.map).y :=
    fn0_of_function_l (ZF.modelsKP W₀)
      (image_function_l j.map j.inj j.full (fn0_function_l k real))
  have onel := signed_result C hw lim wl cof ψ high gh i.map gi U one a real l works b left
  have twor := signed_result D₀ nw nl (j.mem.mpr wl) nc ψ nh gg r.map gr V two
    (a.map j.map) nr l works b right
  exact onel.2.trans twor.2.symm

#print axioms shift
#print axioms retain
#print axioms unchanged
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66

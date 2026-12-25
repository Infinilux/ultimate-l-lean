import UltimateL_WoodinIssue30FixedRestart
/-!
# At every actual cut, read the original signed successful bit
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

variable {w α Ω A P R K Q S : M.Domain}
    (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Ω) (cof : Unbounded C Ω)
    (ao : M.mem α Ω)
    (base : Levy Z w α A P R) (high : Levy Z w Ω K Q S)
    {H f : M.Domain → Prop} (gen : Generic_d M Q S Q H)
    (gf : Generic_d M P R P f) (front : f = cut P H)
local_alias "F" => extension_l M Z P R P f
local_alias "zF" => preserves_zf_l (Levy.poset Z base) Z gf
local_alias "cF" => preserves_zfc_l (Levy.poset Z base) C gf
local_alias "T" => extension_l M Z Q S Q H
variable (j : FullMap M F) (checks : ∀ a, Gval_d M P R P f a (j.map a))

open Window
variable (wl : M.mem w Ω) (ψ : Rt_form_m 4) (l : List Request) (a : Packet M)
  (works : ∀ D : Diagram, Admits D l → Input ψ D → FiniteShell.Output ψ D)
  (r : FullMap F T) (onBase : ∀ d, Gval_d M Q S Q H d (r.map (j.map d)))
  {X : T.Domain} (read : ReadsStar C w Ω Q S H X)

include hw base in
theorem size_at {κ : M.Domain} (oa : M.IsOrdinal α)
    (card : M.IsInfiniteCardinal I w κ) (ak : M.MemberSubset α κ) :
    M.CardinalLessOrEqual I P κ := by
  obtain ⟨U,V,Y,big⟩ := levy_exists Z w κ
  obtain ⟨o,empty⟩ := KP.exists_empty k
  have tail : OrdinaryTail (M:=M) o V V Y := by
    refine ⟨fun p => ⟨fun h => ⟨h,?_⟩,And.left⟩,big.order⟩
    rintro a _ ⟨x,hx,_⟩
    exact empty x hx
  obtain ⟨i,hi⟩ := ZF.exists_inclusionInjection Z I (included C base big hw oa ak)
  obtain ⟨m,hm⟩ := ordinary_middle_size C hw card big tail
  exact ZF.exists_compositionInjection Z I hi hm

include hw lim cof ao base in
theorem prefix_size :
    ∃ μ, M.mem μ Ω ∧ M.CardinalLessOrEqual I P μ := by
  obtain ⟨κ,ko,ak,v,_,hv,above,reg,_⟩ := cof α ao
  have card : M.IsUncountableCardinal I w κ := ⟨reg.isCardinal,hv.eq_l Z.1 hw ▸ above⟩
  exact ⟨κ,ko,size_at C hw base (lim.1.mem ao) ⟨card.1,ZF.exists_inclusionInjection Z I (card.1.1.transitive _ card.2)⟩
    ((lim.1.mem ko).transitive _ ak)⟩

local_alias "ρ" => (r.map ∘ j.map)
include hw lim cof ao base high gen gf front checks wl works onBase read in
set_option maxHeartbeats 1900000 in
theorem read_at_prefix (b : Bool) {y : F.Domain} (real : Fn0_d (M:=F) (j.map w) (j.map w) y)
    (sat : Formula.satisfies (({a.map (ρ) with y := r.map y}).row (ρ w) X) (ask ψ l b)) :
    (issue30VirtualReadSchema ψ).denote (image_env_l j.map (args5 a)) y ↔ b = true := by
  obtain ⟨G,gg,i,e,gi,onto,eq,point,good⟩ := fixed_restart C hw lim cof ao base high
    gen gf front j checks r onBase read
  have pass := (formula_image_l e.map onto (fun _ _ => e.mem.symm) (ask ψ l b) _).mp sat
  let q := {a.map j.map with y := y}
  have hit : Formula.satisfies ((q.map i.map).row (i.map (j.map w)) (e.map X)) (ask ψ l b) := by
    rw [Packet.image_row] at pass
    simp only [q,Packet.map,Function.comp_apply,eq,point _ real] at pass ⊢
    exact pass
  obtain ⟨μ,mo,size⟩ := prefix_size C hw lim cof ao base
  have nw := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP zF) hw
  have nl := (image_limit_kp_iff_l j.map j.inj j.full k (ZF.modelsKP zF)).mp lim
  have nc := survives_limit C (Levy.poset Z base) gf j checks hw lim.1 cof mo size
  have nh := levy_image Z zF j hw high
  have out := signed_result cF nw nl (j.mem.mpr wl) nc ψ nh gg i.map gi (e.map X) good
    q real l works b hit
  rw [shuffle]
  exact (denote_read ψ q zF).trans out.2

#print axioms size_at
#print axioms prefix_size
#print axioms read_at_prefix
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66

import UltimateL_WoodinSmallTail
import UltimateL_WoodinTailJoin
import UltimateL_WoodinSpareCoordinate

/-! An actual generic for a small forcing over a bounded ordinary
extension is embedded into a full ordinary continuation through *its
given prefix*. The extension map commutes for every literal prefix
name, not merely the original ground or old reals. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w α δ K₀ P₀ U₀ K P U : M.Domain} {L : M.Domain → Prop} (low : Levy Z w α K₀ P₀ U₀)
    (high : Levy Z w δ K P U) (h : Generic_d M P₀ U₀ P₀ L)
local_alias "OL" => Levy.poset Z low
local_alias "N" => extension_l M Z P₀ U₀ P₀ L
local_alias "ZN" => preserves_zf_l OL Z h
local_alias "CN" => preserves_zfc_l OL C h
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)
variable (j : FullMap M N) (jg : ∀ x, Gval_d M P₀ U₀ P₀ L x (j.map x))
variable {D R : N.Domain} {Y : N.Domain → Prop} (O : Cond_order_d N D R D) (g : Generic_d N D R D Y)
local_alias "Cut" => extension_l N ZN D R D Y

include jg high O g in
/-- No extra generic, factor isomorphism, surviving cardinal, product
code, top condition, or externally well-foundedness hypothesis. -/
theorem small_extension_into_full_continuation
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (hw : M.IsOmega w) (ad : M.mem α δ) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    (sz : N.CardinalLess J D (j.map δ)) :
    ∃ (G : M.Domain → Prop), Generic_d M P U P G ∧
      (∀ p, L p ↔ M.mem p P₀ ∧ G p) ∧
      ∃ f : FullMap Cut (extension_l M Z P U P G),
        ∀ x y τ, Qval_d M P₀ U₀ P₀ L τ x → Gval_d N D R D Y x y →
          Qval_d M P U P G τ (f.map y) := by
  obtain ⟨κ,β,bd,ob,succ,ak,card,cardN,bound⟩ := spare_coordinate C low h j jg hw ad wd reg sl sz
  obtain ⟨Kb,Pb,Ub,medium⟩ := levy_exists Z w β
  obtain ⟨en,onto⟩ := count
  have countN := extension_countable_l (B := P₀) (R := U₀) (z := P₀) (G := L) Z en onto
  obtain ⟨B,S,tail,H,gh,e,over⟩ := small_into_whole_interval C CN j O g low medium hw ob card succ
    ak cardN bound countN
  have ab : M.MemberSubset α β := fun x hx => ob.transitive κ succ.predecessor_mem x (ak x hx)
  obtain ⟨Gm,gm,same₁,i₁,keep₁,iso⟩ := join_checked_tail C low medium h j jg tail gh (sl.1.1.mem ad) ab hw
  obtain ⟨lift,fix⟩ := iso_to_full iso.symm_l
  let f₁ := e.composed lift
  have retained x y τ (v : Qval_d M P₀ U₀ P₀ L τ x) (xy : Gval_d N D R D Y x y) :
      Qval_d M Pb Ub Pb Gm τ (f₁.map y) := by
    have eq := (fix x _).mp (over x y xy)
    exact eq ▸ keep₁ x τ v
  let Mid := extension_l M Z Pb Ub Pb Gm
  let ZM := preserves_zf_l (Levy.poset Z medium) Z gm
  have countM := extension_countable_l (B := Pb) (R := Ub) (z := Pb) (G := Gm) Z en onto
  obtain ⟨enum,all⟩ := countM
  obtain ⟨p,mp⟩ := gm.inhabited
  obtain ⟨k,ck,full,inj⟩ := check_map_l (Levy.poset Z medium) Z gm mp
  let kk : FullMap M Mid := ⟨k,inj,full⟩
  have kg x : Gval_d M Pb Ub Pb Gm x (kk.map x) :=
    (gval_check_map_l (Levy.poset Z medium) Z gm mp k ck x (k x)).mpr rfl
  obtain ⟨B',S',last⟩ := ordinary_tail_exists C Kb P
  let Qt := image_cond_order_l (ZF.modelsKP Z) ZM.1 kk.map kk.inj kk.full (last.poset C)
  obtain ⟨b,hb,_⟩ := middle_top C hw high last
  have ba := kk.mem.mpr hb
  obtain ⟨K',g',_⟩ := internal_generic_l Qt enum all ba
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP ZM) (kk.map B') (eq ▸ ba))
  obtain ⟨G,gen,same₂,i₂,keep₂,_⟩ := join_checked_tail C medium high gm kk kg last g' ob
    (sl.1.1.transitive.memberSubset bd) hw
  obtain ⟨_,emb,ed⟩ := CheckedRows.initial_embedding C low medium (sl.1.1.mem ad) ab hw
  have inc {p} (hp : M.mem p P₀) := (emb.domain p p ((ed p p).mpr ⟨hp,rfl⟩)).2.2.1
  refine ⟨G,gen,fun p => ?_,f₁.composed i₂,fun x y τ v xy => keep₂ _ τ (retained x y τ v xy)⟩
  exact ⟨fun a => ⟨((same₁ p).mp a).1,((same₂ p).mp ((same₁ p).mp a).2).2⟩,
    fun ⟨hp,gp⟩ => (same₁ p).mpr ⟨hp,(same₂ p).mpr ⟨inc hp,gp⟩⟩⟩

end UltimateL.Intro.WeakCollapse.OrdinaryTailProof

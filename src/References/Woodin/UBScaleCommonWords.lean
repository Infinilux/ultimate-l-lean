import UBScaleChartImage
import UBScaleIndexedNodes
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingFinite

/-! Shared finite-word recovery for two full inclusions into one forcing
extension. This is internal finite-word transfer, not an external
induction through the model's natural numbers. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M N E : Structure.{u}} (Z : M.Models ZF) (W : N.Models ZF) (D : E.Models ZF)
variable (e : CheckedMap M E) (π : CheckedMap N E)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
local_alias "L" => kp_pair_l (ZF.modelsKP D)

include Z W D in
theorem common_finite_word
    {w X k f : M.Domain}
    (hw : M.IsOmega w) {v A l : N.Domain} (hv : N.IsOmega v)
    (hE : E.IsOmega (e.map w))
    (wEq : e.map w=π.map v) (XEq : e.map X=π.map A)
    (kEq : e.map k=π.map l) (kw : M.mem k w) (fn : Fn0_d k X f) :
    ∃ g : N.Domain, Fn0_d l A g ∧ e.map f=π.map g := by
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l I Z hw X
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J W hv A
  have ef := image_fseq_l Z D e.map e.inj e.full hw hE fs
  have pg := image_fseq_l W D π.map π.inj π.full hv (wEq ▸ hE) gs
  have eq : e.map F=π.map G := by
    apply D.1.eq_of_same_members
    intro p
    rw [ef p,pg p,wEq,XEq]
  have fm := (fs f).mpr ⟨k,kw,fn0_function_l (ZF.modelsKP Z) fn⟩
  obtain ⟨g,gg,eg⟩ := (π.full G (e.map f)).mp (eq ▸ e.mem.mpr fm)
  refine ⟨g,?_ ,eg.symm⟩
  apply (rq_fn_image_l W D π.map π.inj π.full l A g).mpr
  rw [←kEq,←XEq,eg]
  exact (rq_fn_image_l Z D e.map e.inj e.full k X f).mp fn

variable (h : M.Domain → N.Domain) (el : ModelElementary h)

include Z W el in
theorem elementary_fn {d A f : M.Domain} (fn : Fn0_d d A f) :
    Fn0_d (h d) (h A) (h f) := by
  let ρ : Env M 3 := ⟨fun i => [d,A,f].get i,fun _ => f⟩
  have read := (fn0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr fn
  have up := el (fn0_m (.bound 0) (.bound 1) (.bound 2))
    (fn0_m_freeClosed _ _ _ rfl rfl rfl) ρ
  exact (fn0_sat_l W.1 (image_env_l h ρ) (.bound 0) (.bound 1) (.bound 2)).mp (up.mp read)

include Z W el in
theorem elementary_rd {a b F : M.Domain} (rd : Rd_entry_d a b F) :
    Rd_entry_d (h a) (h b) (h F) := by
  let ρ : Env M 3 := ⟨fun i => [a,b,F].get i,fun _ => F⟩
  have read := (rd_entry0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr rd
  have up := el (rd_entry0_m (.bound 0) (.bound 1) (.bound 2))
    (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) ρ
  exact (rd_entry0_sat_l W.1 (image_env_l h ρ) (.bound 0) (.bound 1) (.bound 2)).mp (up.mp read)

include Z W D el in
theorem digit_word_fixed {w k s : M.Domain}
    (hw : M.IsOmega w) (kw : M.mem k w)
    (naturals : ∀ n, M.mem n w → e.map n=π.map (h n))
    (sf : Fn0_d k w s) : e.map s=π.map (h s) := by
  have ke := naturals k kw
  have sh := elementary_fn Z W h el sf
  have ef := checked_function Z D e (fn0_function_l (ZF.modelsKP Z) sf)
  have pf := checked_function W D π (fn0_function_l (ZF.modelsKP W) sh)
  have edge n a (na : Rd_entry_d n a s) :
      Rd_entry_d (e.map n) (e.map a) (π.map (h s)) := by
    have ne := naturals n ((hw.isOrdinal (ZF.modelsKP Z)).transitive k kw n (sf.bound_l na).1)
    have ae := naturals a (sf.bound_l na).2
    rw [ne,ae]
    exact (checked_rd_iff W D π (h n) (h a) (h s)).mp (elementary_rd Z W h el na)
  refine ef.1.1.eq_of_pairMember_iff D.1 pf.1.1 (fun n a => ⟨?_,?_⟩)
  · intro na
    obtain ⟨l,b,lb,rfl,rfl⟩ := (image_entries_l e.map e.full
      (fn0_function_l (ZF.modelsKP Z) sf).1.1 n a).mp na
    exact edge l b lb
  · intro na
    have nk := pf.input_mem_of_pairMember na
    obtain ⟨l,lk,rfl⟩ := (e.full k n).mp (ke.symm ▸ nk)
    obtain ⟨b,bw,lb⟩ := sf.2.1 l lk
    have eq := pf.1.2 _ _ _ na (edge l b lb)
    exact eq.symm ▸ (checked_rd_iff Z D e l b s).mp lb

#print axioms common_finite_word
#print axioms digit_word_fixed
end UltimateL.HODSeat.UBScaleSource

import UltimateL_WoodinGHLarsonSmallCollapseCode

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u v w'
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- Two models may have different real sets or powersets in a common
background. Only the existing chart and the actual code real need the
same images. -/
theorem gh_larson_small_collapse_decode_in_common_model
    {H : Structure.{v}} {N : Structure.{w'}}
    (V : H.Models ZF) (B : N.Models ZF)
    (e : FullMap M N) (d : FullMap H N)
    {w P C one r : M.Domain} {w' P' C' one' r' κ F : H.Domain}
    (hw : M.IsOmega w) (ord : H.IsOrdinal κ)
    (samew : d.map w' = e.map w) (sameP : d.map P' = e.map P) (sameC : d.map C' = e.map C)
    (sameone : d.map one' = e.map one) (samer : d.map r' = e.map r)
    (fn : H.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP V)) F w' κ)
    (onto : H.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP V)) F w' κ)
    (code : GhLarsonSmallCollapseReal w' P' C' r' one' F) :
    ∃ α g, M.IsOrdinal α ∧ M.IsSetFunctionFromTo J g w α ∧
      e.map α = d.map κ ∧ e.map g = d.map F := by
  let L := kp_pair_l (ZF.modelsKP B)
  have imOrd := image_ordinal_l d.map d.inj d.full V.1
    (fun _ h => KP.mem_minimal_exists_d (ZF.modelsKP B) h) ord
  have imFn := image_function_l (hEN:=B.1) (hPN:=KP.exists_pair (ZF.modelsKP B)) d.map d.inj d.full fn
  have imOnto : N.IsSetSurjectiveOnto L (d.map F) (d.map w') (d.map κ) := by
    intro a aκ
    obtain ⟨b,bκ,rfl⟩ := (d.full κ a).mp aκ
    obtain ⟨i,iw,ib⟩ := onto b bκ
    exact ⟨d.map i,d.mem.mpr iw,
      (image_entry_iff_l d.map d.inj d.full (KP.exists_pair (ZF.modelsKP V)) B.1 i b F).mp ib⟩
  have imCode := gh_larson_small_collapse_real_image V B d fn.1.1 code
  rw [samew] at imFn imOnto
  rw [samew,sameP,sameC,samer,sameone] at imCode
  exact gh_larson_decode_small_collapse_real Z B e hw imOrd imFn imOnto imCode

#print axioms gh_larson_small_collapse_decode_in_common_model
end UltimateL.Intro.RankMarker

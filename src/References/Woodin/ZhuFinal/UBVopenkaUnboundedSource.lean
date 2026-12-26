import UBVopenkaHartogsColumn
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF) (S : M.Domain)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

theorem vp_canonical_code_unbounded {A w R : M.Domain}
    (real : Baire_d J w R) (sub : M.MemberSubset A R) (od : Ob_d S A)
    (non : ∃ y,M.mem y A) (ss : ∀ α,M.mem α S → M.IsOrdinal α)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ)))
    :
    ∃ a b l z E U,VpCanonicalCode Z S A w a b l z E U ∧
      (∀ y,M.mem y A ↔ VpIndexOutput a b l z E U y) := by
  obtain ⟨C,L,o,F,T,raw,oz,_,hc,hl,ho,hf,ht,carrier,law,name,output⟩ :=
    vp_raw_code_exists Z S real sub od non ss φ closed pay
  obtain ⟨q,a,f,ce⟩ := vp_canonical_enum Z S hc
  obtain ⟨r,b,g,fe⟩ := vp_canonical_enum Z S hf
  obtain ⟨P,prod⟩ := KP.kprod_exists_l K w w
  have bound p k (pk : Rd_entry_d p k T) : M.mem k P := by
    obtain ⟨n,m,pair,h⟩ := (name.1 p k).mp pk
    exact (prod k).mpr ⟨n,h.2.1,m,h.2.2.1,pair⟩
  obtain ⟨l,z,E,U,maps⟩ := vp_index_maps Z ce.1.2.1 fe.1.2.1 oz bound
  exact ⟨a,b,l,z,E,U,⟨C,L,o,F,T,q,r,f,g,raw,ce,fe,maps⟩,fun y =>
    (output y).trans (vp_index_output_equiv Z ce.1.2.1 fe.1.2.1 maps).symm⟩

#print axioms vp_canonical_code_unbounded
end UltimateL.HODSeat.RelativeDegree.Vopenka

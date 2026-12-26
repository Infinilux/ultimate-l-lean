import ColumnZhuBGTarget

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2700000
include CM

/-- Downward closure under literal name evaluation in any actual
transitive ZF receiver containing the old support and accepted set. -/
theorem zhu_value_in_transitive {Y K S τ y : M.Domain}
    (yt : M.TransitiveSet Y) (hn : Nonempty {x // M.mem x Y})
    (CY : (rt_model_l Y hn).Models ZF)
    (ky : M.mem K Y) (sy : M.mem S Y) (ts : M.mem τ S)
    (val : Nv_value_d K S τ y) : M.mem y Y := by
  let N := rt_model_l Y hn
  let i : N.Domain→M.Domain := Subtype.val
  have ii : Function.Injective i := fun _ _ e=>Subtype.ext e
  have ff : ∀ a z,M.mem z (i a)↔∃ b,N.mem b a∧i b=z :=
    fun a z=>⟨fun h=>⟨⟨z,yt a.val a.property z h⟩,h,rfl⟩,by rintro ⟨b,h,rfl⟩;exact h⟩
  let k : N.Domain := ⟨K,ky⟩
  let s : N.Domain := ⟨S,sy⟩
  let t : N.Domain := ⟨τ,yt S sy τ ts⟩
  obtain ⟨P,B,F,ed,ev⟩ := nv_eval_exists_l CY k s
  obtain ⟨v,vB,tv⟩ := ev.function.2.1 t ts
  have im := nv_eval_image_l CY Z i ii ff ed ev
  have val' : Nv_value_d K S τ v.val :=
    ⟨ts,P.val,B.val,F.val,im.1,im.2,(image_entry_iff_l i ii ff (KP.exists_pair (ZF.modelsKP CY)) Z.1 t v F).mp tv⟩
  exact (zhu_named_value_unique CM val' val) ▸ v.property

/-- Two actual low-generic extensions over nested old ranks, with
the lower generic the literal restriction of the higher generic. -/
theorem zhu_bg_inclusion {D Q R K D' Q' R' K' : M.Domain}
    (A : ZhuBGValues CM D Q R K) (B : ZhuLowBackground CM D' Q' R' K')
    (dd : M.MemberSubset D D') (rest : ∀ p,M.mem p K↔M.mem p K'∧M.mem p Q) :
    M.MemberSubset A.base.Y B.Y := by
  obtain ⟨hn,CB⟩ := B.target_native CM
  let N := rt_model_l B.Y hn
  let NZ := ZFC.models_zf_l CB
  have gf := B.ground_filter CM
  have qY := gf.1 Q (dd Q A.base.qD)
  let q : N.Domain := ⟨Q,qY⟩
  let k : N.Domain := ⟨K',gf.2⟩
  obtainₛ j,jr := ⟪p ∈ k | p ∈ q⟫ using (kp_pair_l (ZF.modelsKP NZ))
  have eq : j.val=K := by
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro hp
      let a : N.Domain := ⟨p,B.Ytr j.val j.property p hp⟩
      exact (rest p).mpr ((jr a).mp hp)
    · intro hp
      let a : N.Domain := ⟨p,B.Ytr K' gf.2 p ((rest p).mp hp).1⟩
      exact (jr a).mpr ((rest p).mp hp)
  have kY := eq ▸ j.property
  intro y hy
  obtain ⟨S,τ,sd,ts,supp,v⟩ := A.mem_value CM hy
  exact zhu_value_in_transitive CM B.Ytr hn NZ kY (gf.1 S (dd S sd)) ts v

#print axioms zhu_value_in_transitive
#print axioms zhu_bg_inclusion
end UltimateL.RouteCol

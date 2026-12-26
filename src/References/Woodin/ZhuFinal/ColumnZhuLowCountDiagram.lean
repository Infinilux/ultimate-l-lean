import ColumnZhuLowCountDecode

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include CM
set_option maxHeartbeats 3200000

theorem zhu_low_count_diagram
    {Y w D L B t f F : M.Domain}
    (yt : M.TransitiveSet Y) (hn : Nonempty {x // M.mem x Y})
    (NY : (rt_model_l Y hn).Models ZF)
    (wy : M.mem w Y) (dy : M.mem D Y) (ly : M.mem L Y)
    (tr : M.TransitiveSet B) (map : Mc_iso_d t B F)
    (fi : M.IsSetInjectionFromTo I f t w)
    (dom : ∀ i,Rd_entry_d i i D↔M.mem i w∧∃ a,M.mem a t∧Rd_entry_d a i f)
    (edge : ∀ i j,Rd_entry_d i j L↔M.mem i w∧M.mem j w∧∃ a,M.mem a t∧∃ b,M.mem b t∧
      Rd_entry_d a i f∧Rd_entry_d b j f∧M.mem a b) :
    ∃ by' : M.mem B Y,
      (rt_model_l Y hn).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP NY)) ⟨B,by'⟩ ⟨w,wy⟩ := by
  let N := rt_model_l Y hn
  let i : N.Domain→M.Domain := Subtype.val
  have ii : Function.Injective i := fun _ _ eq=>Subtype.ext eq
  have ff : ∀ a z,M.mem z (i a)↔∃ b,N.mem b a∧i b=z :=
    fun a z=>⟨fun h=>⟨⟨z,yt a.val a.property z h⟩,h,rfl⟩,by rintro ⟨b,h,rfl⟩;exact h⟩
  let d : N.Domain := ⟨D,dy⟩
  let ω : N.Domain := ⟨w,wy⟩
  obtainₛ U,ur := ⟪j ∈ ω | rd_entry0_sat_l(j,j,d)⟫ using (kp_pair_l (ZF.modelsKP NY))
  have dr : ∀ j,M.mem j U.val↔M.mem j w ∧ ∃ a,M.mem a t∧Rd_entry_d a j f := by
    intro j
    constructor
    · intro hj
      let v : N.Domain := ⟨j,yt U.val U.property j hj⟩
      have h := (ur v).mp hj
      exact (dom j).mp ((image_entry_iff_l i ii ff (KP.exists_pair (ZF.modelsKP NY)) Z.1 v v d).mp h.2)
    · intro h
      let v : N.Domain := ⟨j,yt w wy j h.1⟩
      exact (ur v).mpr ⟨h.1,(image_entry_iff_l i ii ff (KP.exists_pair (ZF.modelsKP NY)) Z.1 v v d).mpr ((dom j).mpr h)⟩
  obtainₛ (point) J,jfn,jread := ⟪j ∈ U.val ↦ y ∈ B |
    ∃ a ∈ t,rd_entry0_sat_l(a,j,f) ∧ rd_entry0_sat_l(a,y,F)⟫ using I
  · intro j hj
    obtain ⟨_,a,aT,aj⟩ := (dr j).mp hj
    obtain ⟨y,yb,ay⟩:=map.function.2.1 a aT
    refine ⟨y,yb,⟨a,aT,aj,ay⟩,?_⟩
    intro z ⟨b,bt,bj,bz⟩
    have eq := fi.2 a b j aj bj
    exact map.function.2.2 a aT y yb z (map.function.bound_l bz).2 ay (eq.symm ▸ bz)
  have jiso : Wc_iso_d U.val L B J := by
    refine ⟨tr,fn0_of_function_l (ZF.modelsKP Z) jfn,?_,?_,?_⟩
    · intro y yb
      obtain ⟨a,ay⟩ := map.onto y yb
      have aT := (map.function.bound_l ay).1
      obtain ⟨j,jw,aj⟩ := fi.1.2.2 a aT
      have ju := (dr j).mpr ⟨jw,a,aT,aj⟩
      exact ⟨j,ju,(jread j y).mpr ⟨ju,a,aT,aj,ay⟩⟩
    · intro j ju k ku y yb jy ky
      obtain ⟨_,a,aT,aj,ay⟩ := (jread j y).mp jy
      obtain ⟨_,b,bt,bk,by'⟩ := (jread k y).mp ky
      have eq := map.injective a b y ay by'
      exact fi.1.1.2 a j k aj (eq.symm ▸ bk)
    · intro j ju k ku x xb y yb jx ky
      obtain ⟨_,a,aT,aj,ax⟩ := (jread j x).mp jx
      obtain ⟨_,b,bt,bk,by'⟩ := (jread k y).mp ky
      constructor
      · intro h
        obtain ⟨_,_,a',a't,b',b't,a'j,b'k,ab⟩ := (edge j k).mp h
        have ea := fi.2 a a' j aj a'j
        have eb := fi.2 b b' k bk b'k
        exact (map.member a b x y ax by').mp (ea.symm ▸ eb.symm ▸ ab)
      · intro xy
        exact (edge j k).mpr ⟨((dr j).mp ju).1,((dr k).mp ku).1,a,aT,b,bt,aj,bk,
          (map.member a b x y ax by').mpr xy⟩
  exact zhu_low_count_decode CM yt hn NY wy U.property ly (fun j hj=>((dr j).mp hj).1) jiso

#print axioms zhu_low_count_diagram
end UltimateL.RouteCol

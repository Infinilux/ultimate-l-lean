import ColumnCollapseConstructible
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "K'" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K'

theorem vp_npair_reflect {w NP : N.Domain} (dig : Npair_d J (e.map w) (e.map NP)) :
    Npair_d I w NP := by
  obtain ⟨P,p⟩ := ZF.exists_cartesianProduct W I w w
  have img := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full p
  obtain ⟨Q,q,f⟩ := dig
  have eq := Z.1.eq_of_same_members (e.map P) Q fun a=>(img a).trans (q a).symm
  subst Q
  have fn : Fn0_d P w NP := (rq_fn_image_l W Z e.map e.inj e.full P w NP).mpr (fn0_of_function_l K' f.1.1)
  have entry a b F := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) Z.1 a b F
  refine ⟨P,p,⟨⟨fn0_function_l K fn,fun a b c ac bc=>e.inj (f.1.2 _ _ _ ((entry a c NP).mp ac) ((entry b c NP).mp bc))⟩,?_⟩⟩
  intro b bw
  obtain ⟨a,aP,ab⟩ := f.2 (e.map b) (e.mem.mpr bw)
  obtain ⟨x,xP,rfl⟩ := (e.full P a).mp aP
  exact ⟨x,xP,(entry x b NP).mpr ab⟩

#print axioms vp_npair_reflect
end UltimateL.RouteCol


import ColumnHCCodeCertificate
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate HCDecoded / hcDecoded_m (w o f g b a) in M :=
  ⟪∃ D T F,kc_iso_sat_l(w,o,f,g,b,D,T,F,a)⟫

include Z in
theorem hc_decode_unique {w o f g b x y : M.Domain}
    (hw : M.IsOmega w) (idx : Kc_index_d J w f g) (bf : Fn0_d w w b)
    (a : HCDecoded (M:=M) w o f g b x) (c : HCDecoded (M:=M) w o f g b y) : x=y := by
  obtain ⟨D,T,F,ad⟩ := a
  obtain ⟨E,U,G,cd⟩ := c
  obtain ⟨S,R,_,sub,read⟩ := kc_relation_decode_l Z hw idx bf
  have build {D T F x : M.Domain} (d : Kc_iso_d w o f g b D T F x) :
      Wc_iso_d S R T F := by
    have eq : S=D := Z.1.eq_of_same_members _ _ (fun j=>⟨fun js=>(d.2.1 j (sub j js)).mpr ((read.carrier j).mp js),
      fun jd=>(read.carrier j).mpr ((d.2.1 j (d.1 j jd)).mp jd)⟩)
    subst D
    refine ⟨d.2.2.2.1,d.fn_l,d.2.2.2.2.2.1,d.2.2.2.2.2.2.1,?_⟩
    intro i iS j jS u uT v vT iu jv
    exact (read.edges i j).trans (d.edge_l iu jv)
  have af := build ad
  have cg := build cd
  have eq := af.graph_unique_l Z cg
  exact (fn0_function_l K cg.function).1.2 o x y (eq ▸ ad.root_l) cd.root_l

#print axioms hc_decode_unique
end UltimateL.RouteCol

import ColumnZhuCheckedBornTailSign
import YesMetaZFC.Model.Forcing.Embedding.Rank
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N:Structure.{0}} (ZM:M.Models ZF)(ZN:N.Models ZF)
set_option maxHeartbeats 4500000

/-- Lift the actual low extension isomorphism through the identical
high coordinate forcing. Unlike an isomorphism which only promises
ground check alignment, this carries BOTH directions of all actual
native name evaluations, so bounded real births retain their exact
values. The target generic is the literal image of the first one. -/
theorem zhu_actual_iso_lift_values
    (f:FullMap M N)(onto:Function.Surjective f.map)
    {P R z:M.Domain}(O:Cond_order_d M P R z)
    {G:M.Domain→Prop}(g:Generic_d M P R z G):
    let H:=Em_generic_d f.map G
    Generic_d N (f.map P) (f.map R) (f.map z) H∧
    ∃ h:FullMap (extension_l M ZM P R z G) (extension_l N ZN (f.map P) (f.map R) (f.map z) H),
      Function.Surjective h.map∧
      (∀p,H (f.map p)↔G p)∧
      (∀τ y,Qval_d M P R z G τ y↔Qval_d N (f.map P) (f.map R) (f.map z) H (f.map τ) (h.map y))∧
      (∀a y,Gval_d M P R z G a y↔Gval_d N (f.map P) (f.map R) (f.map z) H (f.map a) (h.map y)):=by
  dsimp only
  let H:=Em_generic_d f.map G
  have elem:Pe_d f.map:=fun φ _ ρ=>formula_image_l f.map onto (fun _ _=>f.mem.symm) φ ρ
  have O':Cond_order_d N (f.map P) (f.map R) (f.map z):=em_order_l ZM.1 ZN.1 f.map elem O
  have hg:Generic_d N (f.map P) (f.map R) (f.map z) H:=
    em_generic_l ZM.1 (ZF.modelsKP ZN) f.map elem g
      (fun q hq=>by
        obtain ⟨p,rfl⟩:=onto q
        exact ⟨p,f.mem.mp hq,rfl⟩) (fun D _=>onto D)
  have accepted p (hp:G p):H (f.map p):=⟨p,hp,rfl⟩
  let h:=em_lift_l ZM.1 ZN.1 f.map elem accepted (P:=P) (R:=R) (z:=z)
  have hi:=em_lift_injective_l ZM ZN f.map elem accepted O g hg
  have hm x y:(extension_l M ZM P R z G).mem x y↔
      (extension_l N ZN (f.map P) (f.map R) (f.map z) H).mem (h x) (h y):=by
    let ρ:Env (extension_l M ZM P R z G) 2:=⟨Fin.cases y (fun _=>x),fun _=>x⟩
    exact em_lift_elementary_l ZM ZN f.map elem accepted O g hg (.mem (.bound 1) .newest)
      (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]) ρ
  have ho:Function.Surjective h:=by
    intro y
    obtain ⟨τ,name,value⟩:=value_name_l y
    obtain ⟨t,rfl⟩:=onto τ
    have named:Name_d M P t:=(em_name_l ZM.1 ZN.1 f.map elem).mpr name
    obtain ⟨v,vv⟩:=name_value_l (R:=R) (z:=z) (U:=G) named
    exact ⟨v,qval_unique_l (em_lift_value_l ZM.1 ZN.1 f.map elem accepted vv) value⟩
  let e:FullMap (extension_l M ZM P R z G) (extension_l N ZN (f.map P) (f.map R) (f.map z) H):=
    ⟨h,hi,fun a y=>by
      obtain ⟨x,rfl⟩:=ho y
      exact ⟨fun p=>⟨x,(hm x a).mpr p,rfl⟩,by
        rintro ⟨v,vp,ve⟩
        exact (hi ve) ▸ (hm v a).mp vp⟩⟩
  have value τ y:Qval_d M P R z G τ y↔Qval_d N (f.map P) (f.map R) (f.map z) H (f.map τ) (h y):=by
    refine ⟨fun yy=>em_lift_value_l ZM.1 ZN.1 f.map elem accepted yy,?_⟩
    intro yy
    obtain ⟨_,nt,_⟩:=value_name_l (h y)
    have name:Name_d N (f.map P) (f.map τ):=qval_name_l yy
    obtain ⟨v,vv⟩:=name_value_l (R:=R) (z:=z) (U:=G) ((em_name_l ZM.1 ZN.1 f.map elem).mpr name)
    exact (hi (qval_unique_l (em_lift_value_l ZM.1 ZN.1 f.map elem accepted vv) yy)) ▸ vv
  have forward a y (hy:Gval_d M P R z G a y):Gval_d N (f.map P) (f.map R) (f.map z) H (f.map a) (h y):=by
    obtain ⟨p,τ,hp,ck,v⟩:=hy
    exact ⟨f.map p,f.map τ,accepted p hp,(em_check_l ZM.1 ZN.1 f.map elem).mp ck,(value τ y).mp v⟩
  refine ⟨hg,e,ho,fun p=>⟨by rintro ⟨q,hq,eq⟩; exact f.inj eq ▸ hq,accepted p⟩,value,fun a y=>⟨forward a y,?_⟩⟩
  intro hy
  obtain ⟨v,vv⟩:=gval_exists_l ZM g a
  exact (hi ((forward a v vv).unique_l O' ZN hg hy)) ▸ vv

#print axioms zhu_actual_iso_lift_values
end UltimateL.RouteCol

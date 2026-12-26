import ColumnZhuWindowGeneric
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
variable {M N:Structure.{0}} (ZM:M.Models ZF) (ZN:N.Models ZF)

include ZM ZN in
theorem zhu_force_iso {φ:Formula 1 4} (hc:φ.FreeClosed)
    (f:M.Domain→N.Domain) (el:Pe_d f) {Q T σ w a τ b p:M.Domain}
    (force:Qs_force_d φ Q T σ w a τ b p):
    Qs_force_d φ (f Q) (f T) (f σ) (f w) (f a) (f τ) (f b) (f p) := by
  obtain ⟨s,t,cs,ct,fr⟩:=force
  let ρ:Env M 4:=⟨fun i=>[σ,s,t,τ].get i,fun _=>σ⟩
  let η:Env N 4:=⟨fun i=>[f σ,f s,f t,f τ].get i,fun _=>f σ⟩
  have eq:∀i,(image_env_l f ρ).bound i=η.bound i:=
    Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k=>k.elim0))))
  exact ⟨f s,f t,(em_check_l ZM.1 ZN.1 f el).mp cs,(em_check_l ZM.1 ZN.1 f el).mp ct,
    (forces_env_l ZN.1 φ hc _ _ eq (f p)).mp ((em_forces_l f el φ hc ρ Q T Q p).mp fr)⟩

/-- Along a genuine surjective membership isomorphism the same accepted
filter has exactly its original image and transports both the literal
name and the forced sign. -/
theorem zhu_window_query_iso {φ:Formula 1 4} (hc:φ.FreeClosed)
    (f:M.Domain→N.Domain) (onto:Function.Surjective f)
    (mem:∀ a b,M.mem a b↔N.mem (f a) (f b)) {Q T σ w a τ b p:M.Domain}
    (O:Cond_order_d M Q T Q) {G:M.Domain→Prop} (gen:Generic_d M Q T Q G)
    {E:Structure.{0}} {k:M.Domain→E.Domain} {l:N.Domain→E.Domain}
    (fixed:∀p,l (f p)=k p) {x:E.Domain}
    (bg:G b) (pg:G p) (force:Qs_force_d φ Q T σ w a τ b p)
    (named:Fn_value_d ZM k Q T Q w τ G x) :
    ∃ H:N.Domain→Prop,Generic_d N (f Q) (f T) (f Q) H∧
      (∀q,H q↔∃p,G p∧f p=q)∧H (f b)∧H (f p)∧
      Qs_force_d φ (f Q) (f T) (f σ) (f w) (f a) (f τ) (f b) (f p)∧
      Fn_value_d ZN l (f Q) (f T) (f Q) (f w) (f τ) H x := by
  have el:Pe_d f:=fun ψ _ env=>formula_image_l f onto mem ψ env
  let H:=Em_generic_d f G
  have h:Generic_d N (f Q) (f T) (f Q) H :=
    em_generic_l ZM.1 (ZF.modelsKP ZN) f el gen
      (fun q hq=>by obtain ⟨p,rfl⟩:=onto q;exact ⟨p,(mem p Q).mpr hq,rfl⟩)
      (fun D _=>onto D)
  exact ⟨H,h,fun _=>Iff.rfl,⟨b,bg,rfl⟩,⟨p,pg,rfl⟩,zhu_force_iso ZM ZN hc f el force,
    named.iso_l ZM ZN f onto mem O gen h (fun p hp=>⟨p,hp,rfl⟩) fixed⟩

#print axioms zhu_force_iso
#print axioms zhu_window_query_iso
end UltimateL.RouteCol

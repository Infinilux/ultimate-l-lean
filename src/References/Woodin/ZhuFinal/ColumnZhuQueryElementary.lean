import ColumnZhuWindowForce
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
variable {M N:Structure.{0}} (ZM:M.Models ZF) (ZN:N.Models ZF)

/-- Elementary lifting of the fixed query only needs the exact small
condition and subset cover, and all natural entries. It does NOT require
the high seed packet, the source model, or the original name to be fixed
as literal sets. -/
theorem zhu_query_elementary {φ:Formula 1 4} (hc:φ.FreeClosed)
    (f:M.Domain→N.Domain) (el:Pe_d f) {Q T σ w a τ b p:M.Domain}
    (conditions:∀q,N.mem q (f Q)→∃p,M.mem p Q∧f p=q)
    (subsets:∀D,N.MemberSubset D (f Q)→∃C,f C=D)
    (omega:∀n,N.mem n (f w)→∃m,M.mem m w∧f m=n)
    (O:Cond_order_d M Q T Q) {G:M.Domain→Prop} (gen:Generic_d M Q T Q G)
    {E:Structure.{0}} {k:M.Domain→E.Domain} {l:N.Domain→E.Domain}
    (fixed:∀p,M.mem p w→l (f p)=k p) {x:E.Domain}
    (bg:G b) (pg:G p) (force:Qs_force_d φ Q T σ w a τ b p)
    (named:Fn_value_d ZM k Q T Q w τ G x) :
    ∃ H:N.Domain→Prop,Generic_d N (f Q) (f T) (f Q) H∧
      (∀q,H q↔∃p,G p∧f p=q)∧H (f b)∧H (f p)∧
      Qs_force_d φ (f Q) (f T) (f σ) (f w) (f a) (f τ) (f b) (f p)∧
      Fn_value_d ZN l (f Q) (f T) (f Q) (f w) (f τ) H x := by
  let H:=Em_generic_d f G
  have h:Generic_d N (f Q) (f T) (f Q) H :=
    em_generic_l ZM.1 (ZF.modelsKP ZN) f el gen conditions subsets
  exact ⟨H,h,fun _=>Iff.rfl,⟨b,bg,rfl⟩,⟨p,pg,rfl⟩,zhu_force_iso ZM ZN hc f el force,
    named.elementary_l ZM ZN f el omega O gen h (fun p hp=>⟨p,hp,rfl⟩) fixed⟩

#print axioms zhu_query_elementary
end UltimateL.RouteCol

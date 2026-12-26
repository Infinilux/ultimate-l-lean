import ColumnZhuNativeNamedRankSign
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000

/-- The exact high continuation packet belongs to the same rank
window, and the literal small forcing and omega are in that window.
These fields determine their native subtype names uniquely. -/
theorem ZhuProbeHighData.pins
    {φ:Formula 1 4} {hc:φ.FreeClosed} {w D lam α Vm a:M.Domain}
    {s:ZhuNonstationaryProbe CM φ hc w D lam α}(h:ZhuProbeHighData CM s Vm a):
    M.mem s.p.val Vm ∧ M.mem s.q.val Vm ∧ M.mem w Vm ∧ M.mem a Vm :=by
  have pin x y (hx:M.mem x s.X) (row:Rd_entry_d x y h.j):M.mem y Vm:=by
    obtain ⟨v,vV,rv⟩:=h.map.1.1.2.2 x hx
    exact (h.map.1.1.1.2 x v y rv row) ▸ vV
  exact ⟨pin _ _ s.p.property (h.fix _ s.pV),pin _ _ s.q.property (h.fix _ s.qV),
    pin _ _ s.wx (h.fix _ (ZF.v_ordinal_mem_l I Z s.rankV s.above)),
    pin _ _ s.ax h.mapA⟩

/-- The genuine signed name from the selected bounded probe now reads
the continuation in the literal rank V_m of the actual whole probe
extension, with the exact same query real, omega and packet. -/
theorem zhu_probe_named_rank_read
    {w D lam α Vm a m:M.Domain}
    (hw:M.IsOmega w) (wm:M.mem w m)
    (reg:M.IsRegularCardinal I m) (strong:M.IsStrongLimitCardinal I m)
    (rank:V_d I m Vm)
    {s:ZhuNonstationaryProbe CM zhuStableContinuationFormula zhuStableContinuationFormula_closed w D lam α}
    (h:ZhuProbeHighData CM s Vm a)
    {G:M.Domain→Prop} (gen:Generic_d M s.p.val s.q.val s.p.val G)
    (j:FullMap M (extension_l M Z s.p.val s.q.val s.p.val G))
    (jg:∀c,Gval_d M s.p.val s.q.val s.p.val G c (j.map c))
    {x:(extension_l M Z s.p.val s.q.val s.p.val G).Domain}
    (xr:Fn0_d (j.map w) (j.map w) x) (sign:Bool)
    (named:ZhuProbeNamedSign CM hw h G j.map x sign):
    let N:=smdl_structure_l I (R:=h.RH) h.dst.1.2.1
    let NZ:=ZFC.models_zf_l (h.cert.native_l I Z hw)
    let p:N.Domain:=⟨s.p.val,(h.pins CM).1⟩
    let q:N.Domain:=⟨s.q.val,(h.pins CM).2.1⟩
    let ω:N.Domain:=⟨w,(h.pins CM).2.2.1⟩
    let aH:N.Domain:=⟨a,(h.pins CM).2.2.2⟩
    let E:=extension_l M Z s.p.val s.q.val s.p.val G
    let L:=extension_l N NZ p q p (G ∘ Subtype.val)
    let EZ:=preserves_zf_l s.O Z gen
    let g:=gen.ground_pull_l (ZF.modelsKP NZ) Z.1 (Subtype.val:N.Domain→M.Domain)
      (fun _ _ eq=>Subtype.ext eq) (smem_full_l I h.dst h.trans)
    let O:=image_cond_order_reflect_l (ZF.modelsKP NZ) Z.1 (Subtype.val:N.Domain→M.Domain)
      (fun _ _ eq=>Subtype.ext eq) (smem_full_l I h.dst h.trans) s.O
    ∃ e:FullMap L E,∃ V:E.Domain,V_d (kp_pair_l (ZF.modelsKP EZ)) (j.map m) V∧
      (∀v,E.mem v V↔∃u,e.map u=v)∧
      (∀ c z,Gval_d N p q p (G ∘ Subtype.val) c z→e.map z=j.map c.val)∧
      ∃ k:N.Domain→L.Domain,∃ y:L.Domain,
        (∀c,Gval_d N p q p (G ∘ Subtype.val) c (k c))∧e.map y=x∧
        (if sign then ZhuStableContinuationQuery (preserves_zf_l O NZ g) (k ω) (k aH) y
         else ¬ZhuStableContinuationQuery (preserves_zf_l O NZ g) (k ω) (k aH) y):=by
  dsimp only
  let N:=smdl_structure_l I (R:=h.RH) h.dst.1.2.1
  let NZ:=ZFC.models_zf_l (h.cert.native_l I Z hw)
  let p0:N.Domain:=⟨s.p.val,(h.pins CM).1⟩
  let q0:N.Domain:=⟨s.q.val,(h.pins CM).2.1⟩
  let w0:N.Domain:=⟨w,(h.pins CM).2.2.1⟩
  let a0:N.Domain:=⟨a,(h.pins CM).2.2.2⟩
  obtain ⟨p,q,σ,ω,aH,τ,b,t,pe,qe,we,ae,empty,g,bg,tg,force,fn⟩:=named
  have ep:p=p0:=Subtype.ext pe
  have eq:q=q0:=Subtype.ext qe
  have ew:ω=w0:=Subtype.ext we
  have ea:aH=a0:=Subtype.ext ae
  subst p;subst q;subst ω;subst aH
  obtain ⟨e,V,vr,rr,base,k,y,z,kg,xy,truth⟩:=zhu_native_named_rank_sign CM (vpQuerySign_closed _ zhuStableContinuationFormula_closed sign)
    h.dst hw wm reg strong rank NZ s.O empty gen j jg xr bg tg force fn
  refine ⟨e,V,vr,rr,base,k,y,kg,xy,?_⟩
  let L:=extension_l N NZ p0 q0 p0 (G ∘ Subtype.val)
  let ρ:Env L 4:=⟨fun i=>[z,k w0,k a0,y].get i,fun _=>z⟩
  have O:Cond_order_d N p0 q0 p0:=image_cond_order_reflect_l (ZF.modelsKP NZ) Z.1
    Subtype.val (fun _ _ eq=>Subtype.ext eq) (smem_full_l I h.dst h.trans) s.O
  have read:=zhuStableContinuationFormula_read (preserves_zf_l O NZ g) ρ
  cases sign
  · exact fun h=>((Formula.satisfies_neg_iff ρ _).mp (by
      simpa only [vpQuerySign,Bool.false_eq_true,ite_false] using truth)) (read.mpr h)
  · exact read.mp (by simpa only [vpQuerySign,ite_true] using truth)

#print axioms ZhuProbeHighData.pins
#print axioms zhu_probe_named_rank_read
end UltimateL.RouteCol

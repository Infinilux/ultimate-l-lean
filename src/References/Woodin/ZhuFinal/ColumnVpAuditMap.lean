import ColumnVpAudit
import YesMetaZFC.SetTheory.Ord.Code.NaturalBound
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem nat_quad_indices_below {w t i j n k r : M.Domain} (hw : M.IsOmega w)
    (tw : M.mem t w) (iw : M.mem i w) (jw : M.mem j w) (nw : M.mem n w)
    (rw : M.mem r w) (kr : M.mem k r) (quad : NatQuad Z t i j n k) :
    M.mem i r ∧ M.mem j r := by
  obtain ⟨d,⟨l,il,ld⟩,dk⟩ := quad
  have lw := oc_pair_natural_l J Z hw iw jw il
  have dw := oc_pair_natural_l J Z hw lw nw ld
  have ow := hw.isOrdinal K
  have or := ow.mem rw
  have ok := or.mem kr
  have dr := ordinal_down_l K (ow.mem dw) or (oc_pair_right_bound_l J Z hw tw dw dk) kr
  have lr := ordinal_down_l K (ow.mem lw) or (oc_pair_left_bound_l J Z hw lw nw ld) dr
  exact ⟨ordinal_down_l K (ow.mem iw) or (oc_pair_left_bound_l J Z hw iw jw il) lr,
    ordinal_down_l K (ow.mem jw) or (oc_pair_right_bound_l J Z hw iw jw il) lr⟩

include Z in
theorem vp_audit_prefix_at {w Q C B L z E T tc tb tz teq tl te tt p q r k : M.Domain}
    (hw : M.IsOmega w) (pf : M.IsSetFunctionFromTo J p w Q)
    (qf : M.IsSetFunctionFromTo J q w Q) (rw : M.mem r w) (kr : M.mem k r)
    (eq : PrefixEq (D:=M) r Q p q) :
    VpAuditAt Z w C B L z E T tc tb tz teq tl te tt p k ↔
    VpAuditAt Z w C B L z E T tc tb tz teq tl te tt q k := by
  have transfer (a b : M.Domain) (af : M.IsSetFunctionFromTo J a w Q)
      (e : PrefixEq (D:=M) r Q a b) :
      VpAuditAt Z w C B L z E T tc tb tz teq tl te tt a k →
      VpAuditAt Z w C B L z E T tc tb tz teq tl te tt b k := by
    rintro ⟨t,tw,i,iw,j,jw,n,nw,quad,u,v,iu,jv,stat⟩
    obtain ⟨ir,jr⟩ := nat_quad_indices_below Z hw tw iw jw nw rw kr quad
    exact ⟨t,tw,i,iw,j,jw,n,nw,quad,u,v,
      (e i ir u (af.output_mem_of_pairMember iu)).mp iu,
      (e j jr v (af.output_mem_of_pairMember jv)).mp jv,stat⟩
  exact ⟨transfer p q pf eq,transfer q p qf (fun i ir a aQ=>(eq i ir a aQ).symm)⟩

include Z in
theorem vp_audit_map {w R Q C B L z E T tc tb tz teq tl te tt o u U : M.Domain}
    (real : Baire_d J w R) (ow : M.mem o w) (uw : M.mem u w)
    (runs : M.IsFunctionSpace J U w Q) :
    ∃ π,M.IsSetFunctionFromTo J π U R ∧ OrdContinuous (D:=M) w Q U R π ∧
      ∀ p c,Rd_entry_d p c π → VpAudit Z w C B L z E T tc tb tz teq tl te tt o u p c := by
  obtainₛ (point) π,pf,pr := ⟪p ∈ U ↦ c ∈ R |
    c ∈ R ∧ VpAudit(w,C,B,L,z,E,T,tc,tb,tz,teq,tl,te,tt,o,u,p,c)⟫ using J
  case total =>
    intro p pu
    exact vp_audit_exists Z real ow uw
  case unique =>
    intro p pu c d ⟨cr,h⟩ ⟨dr,g⟩
    exact vp_audit_unique Z real cr dr h g
  refine ⟨π,pf,?_,fun p c ent=>((pr p c).mp ent).2.2⟩
  intro p pu n nw
  refine ⟨n,nw,?_⟩
  intro q qu eq c cr d dr pc qd k kn a aw
  have h := ((pr p c).mp pc).2.2
  have g := ((pr q d).mp qd).2.2
  have kw := (real.1.isOrdinal K).transitive n nw k kn
  have sameAt : VpAuditAt Z w C B L z E T tc tb tz teq tl te tt p k ↔ VpAuditAt Z w C B L z E T tc tb tz teq tl te tt q k := vp_audit_prefix_at Z real.1 ((runs p).mp pu) ((runs q).mp qu) nw kn eq
  exact (h k kw a aw).trans ((or_congr (and_congr_right fun _=>sameAt)
    (and_congr_right fun _=>not_congr sameAt)).trans ((g k kw a aw).symm))
#print axioms vp_audit_map
end UltimateL.RouteCol

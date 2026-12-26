import UBRelativePayoffTransport
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF) (S : M.Domain)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "N" => hb_model_l Z S
local_alias "W" => hb_model_zf_l Z S
set_option maxHeartbeats 2000000

theorem vp_point_actual_filter {A C L z O x : M.Domain}
    (od : Ob_d S A) (xa : M.mem x A) (carrier : VpCarrier Z S A C)
    (law : VpOrder Z S A C L) (bottom : VpCode Z S A z O)
    (empty : ∀ y,¬ M.mem y O)
    {B R z' : (N).Domain} (eqB : B.val=C) (eqR : R.val=L) (eqz : z'.val=z) :
    ∃ H, M.MemberSubset H C ∧
      (∀ q,M.mem q H ↔ VpPoint Z S A C x q) ∧
      Generic_d N B R z' (fun q => M.mem q.val H) := by
  obtain ⟨b,r,o,bc,rl,oz,_,g⟩ := vp_actual_hod_generic Z od xa carrier law bottom empty
  have eb : b=B := Subtype.ext (bc.trans eqB.symm)
  have er : r=R := Subtype.ext (rl.trans eqR.symm)
  have ez : o=z' := Subtype.ext (oz.trans eqz.symm)
  subst b
  subst r
  subst o
  obtainₛ H,read := ⟪q ∈ C | VpPoint(S,A,C,x,q)⟫
  have hread q : M.mem q H ↔ VpPoint Z S A C x q :=
    (read q).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩
  refine ⟨H,fun q h => ((read q).mp h).1,hread,?_⟩
  have eq : (fun q : (N).Domain => M.mem q.val H) = (fun q => VpPoint Z S A C x q.val) :=
    funext fun q => propext (hread q.val)
  rw [eq]
  exact g

theorem vp_top_accepted {A C L : M.Domain}
    (carrier : VpCarrier Z S A C) (law : VpOrder Z S A C L)
    {B R z' b : (N).Domain} (eqB : B.val=C) (eqR : R.val=L)
    (top : VpCode Z S A b.val A)
    {H : M.Domain} (generic : Generic_d N B R z' (fun q => M.mem q.val H)) :
    M.mem b.val H := by
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨q,qH⟩ := generic.inhabited
  have qc : M.mem q.val C := eqB ▸ (generic.proper q qH).1
  have bc := (carrier b.val).mpr ⟨A,top⟩
  obtain ⟨F,f⟩ := (carrier q.val).mp qc
  have qble : Rd_entry_d q.val b.val L := (law.1 q.val b.val).mpr
    ⟨qc,bc,F,A,f,top,f.1⟩
  exact generic.upward q b qH (show M.mem b.val B.val from eqB.symm ▸ bc)
    ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 q b R).mpr
      (show Rd_entry_d q.val b.val R.val from eqR.symm ▸ qble))

/-- The same name and formula are evaluated by the ordinary truth
lemma in every true HOD-generic extension whose filter is an actual
set in the ambient model. The ambient payoff is tested in L(S,y),
not by claiming that the entire forcing extension is elementary. -/
theorem vp_forcing_payoff {B R z b s σ τ : (N).Domain} {H y : M.Domain}
    (order : Cond_order_d N B R z)
    (generic : Generic_d N B R z (fun q => M.mem q.val H))
    (sub : M.MemberSubset H B.val) (hb : M.mem b.val H)
    (hs : s.val=S) (ck : Check_d N b s σ) (ns : Name_d N B σ)
    (nt : Name_d N B τ) (value : HodVal Z S B H τ y)
    (φ : Formula 1 2) (closed : φ.FreeClosed) (sign : Bool) :
    let ψ := if sign then vpPay_m φ else .neg (vpPay_m φ)
    let ρ : Env N 2 := ⟨fun i => [σ,τ].get i,fun _ => σ⟩
    let η : Env M 2 := ⟨fun i => [S,y].get i,fun _ => S⟩
    (∃ p,M.mem p.val H ∧ Forces_d N B R z ψ ρ p) ↔ Formula.satisfies η ψ := by
  intro ψ ρ η
  let G : (N).Domain → Prop := fun q => M.mem q.val H
  let E := extension_l N W B R z G
  let ZE := preserves_zf_l order W generic
  obtain ⟨j,read,ground⟩ := hod_forcing_ground_map Z S order generic sub
  have allOrd α (ha : M.IsOrdinal α) : ∃ x,E.IsOrdinal x ∧ j.map x=α := by
    let a : (N).Domain := ⟨α,ha_ordinal_l Z false S ha⟩
    obtain ⟨x,v⟩ := gval_exists_l W generic a
    have eq : j.map x=α := ground a x v
    exact ⟨x,(KP.kp_ord_image_l (ZF.modelsKP ZE) K j.map j.inj j.full).mpr (eq.symm ▸ ha),eq⟩
  obtain ⟨a,av⟩ := name_value_l (R:=R) (z:=z) (U:=G) ns
  obtain ⟨x,xv⟩ := name_value_l (R:=R) (z:=z) (U:=G) nt
  have ae : j.map a=S := (ground s a ⟨b,σ,hb,ck,av⟩).trans hs
  have xe : j.map x=y := read τ x y xv value
  let μ : Env E 2 := ⟨fun i=>[a,x].get i,fun _=>a⟩
  have vals : Env_val_d W ρ μ := by
    intro u
    cases u with
    | bound i => exact Fin.cases av (Fin.cases xv (fun i=>i.elim0)) i
    | free _ => exact av
  have same : (image_env_l j.map μ).bound = η.bound := by
    funext i
    exact Fin.cases ae (Fin.cases xe (fun i=>i.elim0)) i
  have pc := vpPay_closed φ closed
  have ps : ψ.FreeClosed := by
    cases sign
    · exact pc
    · exact pc
  have transfer : Formula.satisfies μ ψ ↔ Formula.satisfies η ψ := by
    have eq := vpPay_image Z ZE j allOrd φ closed μ
    cases sign
    · exact (not_congr eq).trans (Formula.closed_env_l ψ ps same)
    · exact eq.trans (Formula.closed_env_l ψ ps same)
  exact (forcing_truth_l order W generic ψ ps ρ μ vals).trans transfer

theorem vp_point_output {w R A C T H x y : M.Domain}
    (real : Baire_d J w R) (od : Ob_d S A) (sub : M.MemberSubset A R)
    (xa : M.mem x A) (carrier : VpCarrier Z S A C) (name : VpName Z S A C w T)
    (point : ∀ q,M.mem q H ↔ VpPoint Z S A C x q)
    (value : ∀ k,M.mem k y ↔ ∃ q,M.mem q H ∧ Rd_entry_d q k T) : y=x := by
  apply Z.1.eq_of_same_members
  intro k
  constructor
  · intro ky
    obtain ⟨q,qH,qk⟩ := (value k).mp ky
    obtain ⟨n,m,pair,_⟩ := (name.1 q k).mp qk
    obtain ⟨u,up,ux⟩ := (vp_point_realizes Z real od sub xa carrier name n m).mpr
      ⟨q,k,(point q).mp qH,pair,qk⟩
    exact kpair_unique_l M Z.1 up pair ▸ ux
  · intro kx
    obtain ⟨n,m,pair⟩ := ((real.2 x).mp (sub x xa)).1.1 k kx
    obtain ⟨q,u,qx,up,qu⟩ := (vp_point_realizes Z real od sub xa carrier name n m).mp
      ⟨k,pair,kx⟩
    exact kpair_unique_l M Z.1 up pair ▸ (value u).mpr ⟨q,(point q).mpr qx,qu⟩

#print axioms vp_forcing_payoff
#print axioms vp_point_actual_filter
#print axioms vp_point_output
end UltimateL.HODSeat.RelativeDegree.Vopenka

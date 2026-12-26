import UBStrongCodeExternalFilter
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF) (S : M.Domain)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "N" => hb_model_l Z S
local_alias "W" => hb_model_zf_l Z S
set_option maxHeartbeats 2400000

/-- No nonzero condition in the *local* HOD ground can force
the negation of the original payoff. Tested by a point-generic
filter in the very local factor, so no external absoluteness of
ordinal definability is assumed. -/
theorem vp_local_no_bad_force {w R A C L z O T : M.Domain}
    (real : Baire_d J w R) (sub : M.MemberSubset A R) (od : Ob_d S A)
    (carrier : VpCarrier Z S A C) (law : VpOrder Z S A C L)
    (bottom : VpCode Z S A z O) (empty : ∀ y,¬ M.mem y O) (name : VpName Z S A C w T)
    {B R' z' b D s σ τ p : (N).Domain} (eqB : B.val=C) (eqR : R'.val=L)
    (eqz : z'.val=z) (eqD : D.val=T) (top : VpCode Z S A b.val A) (hs : s.val=S)
    (order : Cond_order_d N B R' z')
    (ck : Check_d N b s σ) (ns : Name_d N B σ) (nt : Name_d N B τ)
    (rows : ∀ s q,Entry_d N s q τ ↔ ∃ k,Entry_d N q k D ∧ Check_d N b k s)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ)))
    (pc : (N).mem p B) (pn : p≠z') :
    ¬ Forces_d N B R' z' (.neg (vpPay_m φ)) (⟨fun i=>[σ,τ].get i,fun _=>σ⟩ : Env N 2) p := by
  intro force
  have pc' : M.mem p.val C := eqB ▸ pc
  obtain ⟨F,f⟩ := (carrier p.val).mp pc'
  have someY : ∃ u,M.mem u F := by
    apply Classical.byContradiction
    intro h
    have eq : F=O := Z.1.eq_of_same_members _ _ fun u=>
      ⟨fun uF=>(h ⟨u,uF⟩).elim,fun uO=>(empty u uO).elim⟩
    subst F
    exact pn (Subtype.ext ((vp_code_index_unique Z f bottom).trans eqz.symm))
  obtain ⟨u,uF⟩ := someY
  have ua := f.1 u uF
  obtain ⟨H',H'sub,point,g'⟩ := vp_point_actual_filter Z S od ua carrier law bottom empty eqB eqR eqz
  have pH' : M.mem p.val H' := (point p.val).mpr ⟨pc',F,f,uF⟩
  have hb' := vp_top_accepted Z S carrier law eqB eqR top g'
  obtain ⟨u',vu'⟩ := hod_val_total Z S (H:=H') nt
  obtain ⟨a,ta⟩ := name_value_l (R:=R') (z:=z') (U:=fun q=>M.mem q.val H') nt
  have vu := weighted_name_actual_value Z S order g' hb' rows ta vu'
  have sameVal := vp_point_output Z S real od sub ua carrier name point (fun k=>
    (vu k).trans (show (∃ q,M.mem q H' ∧ Rd_entry_d q k D.val) ↔
      ∃ q,M.mem q H' ∧ Rd_entry_d q k T from eqD.symm ▸ Iff.rfl))
  subst u'
  have bad := (vp_forcing_payoff Z S order g' (eqB.symm ▸ H'sub) hb' hs ck ns nt vu' φ closed false).mp
    ⟨p,pH',force⟩
  exact bad ((pay u (sub u ua)).mp ua)

#print axioms vp_local_no_bad_force
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong

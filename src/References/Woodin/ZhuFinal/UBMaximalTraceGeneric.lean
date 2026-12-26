import UBVopenkaLocalColumns
import ColumnGenericSubsetTransfer
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2500000

/-- A genuine enumeration of the old ground reals is coded by a
real together with the fixed base x. The ordinal code does not
need to be part of the real packet. -/
theorem vp_ground_reals_packet {W E : Structure.{0}} (CW : W.Models ZFC) (CE : E.Models ZFC)
    (k : FullMap W E) {w x B : W.Domain} {g : E.Domain}
    (hw : W.IsOmega w) (xf : Fn0_d w w x)
    (br : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CW))) w B)
    (gf : E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) g (k.map w) (k.map B)) :
    ∃ p b o f h D T F,KPair_d E p (k.map x) g ∧ (∀ a,¬ E.mem a o) ∧
      Kc_index_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) (k.map w) f h ∧
      Bc_binary_d (k.map w) b ∧ Kc_iso_d (k.map w) o f h b D T F p := by
  let V := ZFC.models_zf_l CW
  let U := ZFC.models_zf_l CE
  let I := kp_pair_l (ZF.modelsKP U)
  have ew := image_omega_kp_l k.map k.inj k.full V (ZF.modelsKP U) hw
  have xhc := hc_actual_image V U k (actual_real_hc_zf V hw xf)
  have ghc := hc_actual_function CE ew (ZF.exists_inclusionInjection U I (fun _ h=>h)) gf
    (fun n nw=>hc_nat CE ew nw) (fun i a ia=>by
      obtain ⟨v,vB,rfl⟩ := (k.full B a).mp (gf.output_mem_of_pairMember ia)
      exact hc_actual_image V U k (actual_real_hc_zf V hw (fn0_of_function_l (ZF.modelsKP V) ((br.2 v).mp vB))))
  obtain ⟨p,pp⟩ := I.total (k.map x) g
  obtain ⟨C,h,cover⟩ := hc_actual_pair CE ew xhc ghc pp
  obtain ⟨o,oe,ow⟩ := ew.1.1
  obtain ⟨f,h',idx⟩ := kc_index_exists_l U ew
  obtain ⟨b,D,F,bb,code⟩ := kc_object_encode_l U ew ow idx cover
  exact ⟨p,b,o,f,h',D,C,F,pp,oe,idx,bb,code⟩

/-- Bounded code trace in an actual collapse extension of L(S,x).
The same original phi, source P, ambient A and original ground
real set are used. No assumption that P belongs L(S,x). -/
theorem vp_generic_trace_capture {w R o S P c x U a A : M.Domain}
    (real : Baire_d J w R)
    (cone : ∀ y,M.mem y R → RelLe (M:=M) o c y → RelativeIncl (M:=M) R P S y)
    (xr : M.mem x R) (cx : RelLe (M:=M) o c x)
    (su : Seed (M:=M) S x U)
    (sub : M.MemberSubset A R)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔ Formula.satisfies
      (⟨fun i=>[P,y].get i,fun _=>P⟩ : Env M 2) (vpPay_m φ)))
    (CW : (relativeModel Z U).Models ZFC)
    {B Q L : (relativeModel Z U).Domain} {H : M.Domain}
    (br : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CW)))
      ⟨w,la_ordinal_l U (ZF.models_kpi_l Z) su.transitive (real.1.isOrdinal K)⟩ B)
    (lawA : ∀ y,M.mem y a ↔ M.mem y A ∧ M.mem y B.val)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CW)))
      ⟨w,la_ordinal_l U (ZF.models_kpi_l Z) su.transitive (real.1.isOrdinal K)⟩ B Q)
    (order : ∀ p q,Rd_entry_d p q L ↔ (relativeModel Z U).mem p Q ∧ (relativeModel Z U).mem q Q ∧
      (relativeModel Z U).MemberSubset q p)
    (O : Cond_order_d (relativeModel Z U) Q L Q)
    (hH : M.MemberSubset H Q.val)
    (gen : Generic_d (relativeModel Z U) Q L Q (fun p=>M.mem p.val H)) :
    let W := relativeModel Z U
    let TW := ZFC.models_zf_l CW
    let E := extension_l W TW Q L Q (fun p=>M.mem p.val H)
    ∃ (anchor : W.Domain) (j : FullMap E M) (u : E.Domain),
      M.mem anchor.val H ∧ j.map u=a ∧
      ∀ (a0 s : W.Domain) (y : E.Domain),Check_d W anchor a0 s →
        Qval_d W Q L Q (fun p=>M.mem p.val H) s y → j.map y=a0.val := by
  let W := relativeModel Z U
  let V := ZFC.models_zf_l CW
  let I := kp_pair_l (ZF.modelsKP V)
  let e : FullMap W M := ⟨Subtype.val,(la_inner_l Z su.transitive).inj,(la_inner_l Z su.transitive).full⟩
  let w0 : W.Domain := ⟨w,la_ordinal_l U (ZF.models_kpi_l Z) su.transitive (real.1.isOrdinal K)⟩
  let x0 : W.Domain := ⟨x,su.contains_right Z⟩
  let S0 : W.Domain := ⟨S,su.contains_left Z⟩
  let E := extension_l W V Q L Q (fun p=>M.mem p.val H)
  obtain ⟨CE,b,k,j,g,bg,law,align,gf,go⟩ := actual_collapse_generic_envelope CW Z e br.1
    (baire_nonempty_l I V br) space order O hH gen
  let W' := ZFC.models_zf_l CE
  let J' := kp_pair_l (ZF.modelsKP W')
  have ew := image_omega_kp_l k.map k.inj k.full V (ZF.modelsKP W') br.1
  have xf := (rq_fn_image_l V Z e.map e.inj e.full w0 w0 x0).mpr (fn0_of_function_l K ((real.2 x).mp xr))
  obtain ⟨pair,t,zero,f,h,D,Y,F,pp,ze,idx,tb,code⟩ := vp_ground_reals_packet CW CE k br.1 xf br gf
  let y := j.map t
  have yr : M.mem y R := by
    have yf := (rq_fn_image_l W' Z j.map j.inj j.full (k.map w0) (k.map w0) t).mp tb.1
    rw [align w0] at yf
    exact (real.2 y).mpr (fn0_function_l K yf)
  have unpack B₀ U' (s : Seed (M:=M) B₀ y U') : La_d U' x ∧ La_d U' (j.map g) := by
    have h := relative_packet_unpack W' Z j ew ze idx tb.1 code pp s
    simpa only [align x0] using h
  obtain ⟨U₀,s₀⟩ := seed_exists Z o y
  have cy := rel_le_trans Z cx ((rel_le_seed Z s₀).mpr (unpack o U₀ s₀).1)
  obtain ⟨UP,sp⟩ := seed_exists Z P y
  obtain ⟨US,ss⟩ := seed_exists Z S y
  let K0 := relativeModel Z UP
  let Z0 := la_model_zf_l UP Z sp.transitive
  let n : FullMap K0 M := ⟨Subtype.val,(la_inner_l Z sp.transitive).inj,(la_inner_l Z sp.transitive).full⟩
  let v : K0.Domain := ⟨w,la_ordinal_l UP (ZF.models_kpi_l Z) sp.transitive (real.1.isOrdinal K)⟩
  let P0 : K0.Domain := ⟨P,sp.contains_left Z⟩
  let g0 : K0.Domain := ⟨j.map g,(unpack P UP sp).2⟩
  have vv := la_omega_l UP Z sp.transitive real.1
  obtain ⟨r,br0⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP Z0)) Z0 vv
  have ords α (ha : M.IsOrdinal α) :
      ∃ q : K0.Domain,K0.IsOrdinal q ∧ n.map q=α := by
    let q : K0.Domain := ⟨α,la_ordinal_l UP (ZF.models_kpi_l Z) sp.transitive ha⟩
    exact ⟨q,(image_ordinal_kp_iff_l n.map n.inj n.full (ZF.modelsKP Z0) K).mpr ha,rfl⟩
  obtain ⟨d,_,dr,_⟩ := vp_local_payoff_generic Z Z0 n ords (s:=P0) real br0 rfl sub φ closed pay
  obtain ⟨rb,rv,read⟩ := preimage_binary Z0 Z n (g:=g0) (a:=d) vv
  have rr := (real.2 rb.val).mpr (fn0_function_l K ((rq_fn_image_l Z0 Z n.map n.inj n.full v v rb).mp rv.1))
  have rs := cone y yr cy rb.val rr ((rel_le_seed Z sp).mpr rb.property)
  have allord α (ha : M.IsOrdinal α) : ∃ q,j.map q=α := by
    let t₀ : W.Domain := ⟨α,la_ordinal_l U (ZF.models_kpi_l Z) su.transitive ha⟩
    exact ⟨k.map t₀,align t₀⟩
  obtain ⟨b',be⟩ := seed_full_contains W' Z j allord (align S0) (show j.map t=y from rfl) ss
    ((rel_le_seed Z ss).mp rs)
  have gs := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) j.map j.inj j.full gf
  have range (i z : M.Domain) (za : Rd_entry_d i z (j.map g)) : M.mem z B.val :=
    show M.mem z (e.map B) from align B ▸ gs.output_mem_of_pairMember za
  have gr z (za : M.mem z B.val) : M.mem z R := by
    obtain ⟨u,ub,rfl⟩ := (e.full B z).mp za
    exact (real.2 (e.map u)).mpr (image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ((br.2 u).mp ub))
  have rsub z i (iz : Rd_entry_d i z (j.map g)) : M.mem z (n.map r) := by
    obtain ⟨i',z',iz',_,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z0) Z.1 n.map n.inj n.full (show Rd_entry_d i z (n.map g0) from iz)
    have fn := ((real.2 _).mp (gr _ (range i (n.map z') iz)))
    exact n.mem.mpr ((br0.2 z').mpr (fn0_function_l (ZF.modelsKP Z0)
      ((rq_fn_image_l Z0 Z n.map n.inj n.full v v z').mpr (fn0_of_function_l K fn))))
  have sub' : M.MemberSubset a (j.map (k.map B)) := (align B).symm ▸ (fun z za=>((lawA z).mp za).2)
  have read' i (iw : M.mem i (j.map (k.map w0))) : BinaryPositive (M:=M) (j.map b') i ↔
      ∃ z,Rd_entry_d i z (j.map g) ∧ M.mem z a := by
    rw [be]
    apply (read i ((align w0) ▸ iw)).trans
    apply exists_congr; intro z
    apply and_congr_right; intro iz
    constructor
    · intro zd; exact (lawA z).mpr ⟨((dr z).mp zd).1,range i z iz⟩
    · intro za; exact (dr z).mpr ⟨((lawA z).mp za).1,rsub z i iz⟩
  obtain ⟨u,ue⟩ := binary_collapse_reconstruct W' Z j gf go sub' read'
  exact ⟨b,j,u,bg,ue,fun a s y cs sy=>checked_name_matches_ground_anchor Z V e O hH gen bg j law cs sy⟩

#print axioms vp_ground_reals_packet
#print axioms vp_generic_trace_capture
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong

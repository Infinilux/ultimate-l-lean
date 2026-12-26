import ColumnCollapseSubsetCode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

include Z in
theorem generic_subset_transfer {w R o S T c x U V α a : M.Domain}
    (real : Baire_d J w R)
    (cone : ∀ y,M.mem y R → RelLe (M:=M) o c y → RelativeIncl (M:=M) R S T y)
    (xr : M.mem x R) (cx : RelLe (M:=M) o c x)
    (su : Seed (M:=M) S x U) (tv : Seed (M:=M) T x V)
    (oα : M.IsOrdinal α) (ane : ∃ d,M.mem d α)
    (aU : La_d U a) (sub : M.MemberSubset a α)
    (CW : (relativeModel Z V).Models ZFC)
    {P L : (relativeModel Z V).Domain} {H : M.Domain}
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CW)))
      ⟨w,la_ordinal_l V (ZF.models_kpi_l Z) tv.transitive (real.1.isOrdinal K)⟩
      ⟨α,la_ordinal_l V (ZF.models_kpi_l Z) tv.transitive oα⟩ P)
    (order : ∀ p q,Rd_entry_d p q L ↔ (relativeModel Z V).mem p P ∧ (relativeModel Z V).mem q P ∧
      (relativeModel Z V).MemberSubset q p)
    (O : Cond_order_d (relativeModel Z V) P L P)
    (hH : M.MemberSubset H P.val)
    (gen : Generic_d (relativeModel Z V) P L P (fun p=>M.mem p.val H)) :
    let W := relativeModel Z V
    let TW := ZFC.models_zf_l CW
    let E := extension_l W TW P L P (fun p=>M.mem p.val H)
    ∃ (anchor : W.Domain) (j : FullMap E M) (u : E.Domain),
      M.mem anchor.val H ∧ j.map u=a ∧
      ∀ (a0 s : W.Domain) (y : E.Domain),Check_d W anchor a0 s →
        Qval_d W P L P (fun p=>M.mem p.val H) s y → j.map y=a0.val := by
  let W := relativeModel Z V
  let TW := ZFC.models_zf_l CW
  let I := kp_pair_l (ZF.modelsKP TW)
  let e : FullMap W M := ⟨Subtype.val,(la_inner_l Z tv.transitive).inj,(la_inner_l Z tv.transitive).full⟩
  let w0 : W.Domain := ⟨w,la_ordinal_l V (ZF.models_kpi_l Z) tv.transitive (real.1.isOrdinal K)⟩
  let α0 : W.Domain := ⟨α,la_ordinal_l V (ZF.models_kpi_l Z) tv.transitive oα⟩
  let x0 : W.Domain := ⟨x,tv.contains_right Z⟩
  let t0 : W.Domain := ⟨T,tv.contains_left Z⟩
  have ww : W.IsOmega w0 := la_omega_l V Z tv.transitive real.1
  have αne : ∃ d,W.mem d α0 := by
    obtain ⟨d,da⟩ := ane
    exact ⟨⟨d,la_ordinal_l V (ZF.models_kpi_l Z) tv.transitive (oα.mem da)⟩,da⟩
  let E := extension_l W TW P L P (fun p=>M.mem p.val H)
  obtain ⟨CE,b,k,j,g,bg,law,align,gf,go⟩ := actual_collapse_generic_envelope CW Z e ww αne space order O hH gen
  let TE := ZFC.models_zf_l CE
  let KE := ZF.modelsKP TE
  let JE := kp_pair_l KE
  have ew := image_omega_kp_l k.map k.inj k.full TW KE ww
  have oα0 : W.IsOrdinal α0 := (image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP TW) K).mpr oα
  have oα' := (image_ordinal_kp_iff_l k.map k.inj k.full (ZF.modelsKP TW) KE).mp oα0
  have xf := (rq_fn_image_l TW Z e.map e.inj e.full w0 w0 x0).mpr (fn0_of_function_l K ((real.2 x).mp xr))
  have xef := (rq_fn_image_l TW TE k.map k.inj k.full w0 w0 x0).mp xf
  obtain ⟨p,b',zero,f,h,D,Y,F,pp,oe,idx,bb,cert⟩ := hc_surj_pair_code CE ew oα' xef gf go
  let y := j.map b'
  have yr : M.mem y R := by
    have yf := (rq_fn_image_l TE Z j.map j.inj j.full (k.map w0) (k.map w0) b').mp bb.1
    rw [align w0] at yf
    exact (real.2 y).mpr (fn0_function_l K yf)
  have unpack B U' (us : Seed (M:=M) B y U') : La_d U' x ∧ La_d U' (j.map g) := by
    have h := relative_packet_unpack TE Z j ew oe idx bb.1 cert pp us
    simpa only [align x0] using h
  obtain ⟨V0,s0⟩ := seed_exists Z o y
  have xy := (rel_le_seed Z s0).mpr (unpack o V0 s0).1
  have cy := rel_le_trans Z cx xy
  obtain ⟨U',s'⟩ := seed_exists Z S y
  obtain ⟨V',t'⟩ := seed_exists Z T y
  have au' := seed_mono_both Z su (s'.contains_left Z) (unpack S U' s').1 s'.transitive aU
  let N := relativeModel Z U'
  let NZ := la_model_zf_l U' Z s'.transitive
  let n : FullMap N M := ⟨Subtype.val,(la_inner_l Z s'.transitive).inj,(la_inner_l Z s'.transitive).full⟩
  let w' : N.Domain := ⟨w,la_ordinal_l U' (ZF.models_kpi_l Z) s'.transitive (real.1.isOrdinal K)⟩
  let g' : N.Domain := ⟨j.map g,(unpack S U' s').2⟩
  let a' : N.Domain := ⟨a,au'⟩
  have nw := la_omega_l U' Z s'.transitive real.1
  obtain ⟨r,rb,read⟩ := preimage_binary NZ Z n (g:=g') (a:=a') nw
  have rr := (real.2 r.val).mpr (fn0_function_l K ((rq_fn_image_l NZ Z n.map n.inj n.full w' w' r).mp rb.1))
  have rt := cone y yr cy r.val rr ((rel_le_seed Z s').mpr r.property)
  have allord a (oa : M.IsOrdinal a) : ∃ i,j.map i=a := by
    let t : W.Domain := ⟨a,la_ordinal_l V (ZF.models_kpi_l Z) tv.transitive oa⟩
    exact ⟨k.map t,align t⟩
  obtain ⟨r',re⟩ := seed_full_contains TE Z j allord (align t0) (show j.map b'=y from rfl) t'
    ((rel_le_seed Z t').mp rt)
  have sub' : M.MemberSubset a (j.map (k.map α0)) := (align α0).symm ▸ sub
  have read' i (iw : M.mem i (j.map (k.map w0))) : BinaryPositive (M:=M) (j.map r') i ↔
      ∃ t,Rd_entry_d i t (j.map g) ∧ M.mem t a := by
    have h := read i ((align w0) ▸ iw)
    rw [re]
    exact h
  obtain ⟨u,ue⟩ := binary_collapse_reconstruct TE Z j gf go sub' read'
  exact ⟨b,j,u,bg,ue,fun a s y cs sy=>checked_name_matches_ground_anchor Z TW e O hH gen bg j law cs sy⟩

#print axioms generic_subset_transfer
end UltimateL.RouteCol

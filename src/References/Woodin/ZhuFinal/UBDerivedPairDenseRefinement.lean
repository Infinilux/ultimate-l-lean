import UBDerivedLocalBranchStable
import UBDerivedBoundedDescent
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 5000000

def VpPairNamesLaw (P L p0 w R Y W τT τS τB:M.Domain) (O:Cond_order_d M P L P):Prop:=
  ∀H,(hg:Generic_d M P L P H)→H p0→
    ∀(k:FullMap M (extension_l M Z P L P H)),(∀a,Gval_d M P L P H a (k.map a))→
    ∀T' S' B',Qval_d M P L P H τT T'→Qval_d M P L P H τS S'→Qval_d M P L P H τB B'→
      VpComplementHC (preserves_zf_l O Z hg) (k.map w) (k.map R) (k.map Y) (k.map W) T' S' B'
include Z in
theorem vp_actual_pair_refines_to_rows {w R F X U P L b p0 τT τS τB W Y HT HS VT VS p x:M.Domain}
    (count:∃d:Nat→M.Domain,Function.Surjective d)
    (real:Baire_d I w R)(dc:Dc_d I w)(space:Fseq_space_d I w X F)
    (ult:Maximal_d (ℳ:=M) X U)(cc:FilterZF.Cc_d w X U)
    (O:Cond_order_d M P L P)(bp:M.mem b P)(top:∀q,M.mem q P→Rd_entry_d q b L)
    (p0P:M.mem p0 P)(pp:M.mem p P)(p0p:Rd_entry_d p p0 L)
    (nt:Name_d M P τT)(ns:Name_d M P τS)(nb:Name_d M P τB)
    (pc:∀p,M.mem p P↔MathiasCondition Z w F X U p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (tfn:M.IsSetFunctionFromTo I HT F VT)(sfn:M.IsSetFunctionFromTo I HS F VS)
    (tread:∀t T,Rd_entry_d t T HT→VpPureNodeTree Z w F X U P L b p0 τT t W T)
    (sread:∀t S,Rd_entry_d t S HS→VpPureNodeTree Z w F X U P L b p0 τS t W S)
    (law:VpPairNamesLaw Z P L p0 w R Y W τT τS τB O)(xr:M.mem x R):
    ∃q t C,Below_d M P L P q p∧KPair_d M q t C∧MathiasTree Z w F X U t C∧
      (VpRowProjection Z w Y W HT t x∨VpRowProjection Z w Y W HS t x):=by
  obtain ⟨d,onto⟩:=count
  obtain ⟨G,gen,pg⟩:=internal_generic_l O d onto pp (fun eq=>KP.mem_irrefl_d K P (eq ▸ pp))
  have bg:=gen.upward p b pg bp (top p pp)
  have p0g:=gen.upward p p0 pg p0P p0p
  let ZE:=preserves_zf_l O Z gen
  let KE:=ZF.modelsKP ZE
  obtain ⟨em,ck,full,inj⟩:=check_map_l O Z gen bg
  let e:FullMap M (extension_l M Z P L P G):=⟨em,inj,full⟩
  have ground a:Gval_d M P L P G a (e.map a):=(gval_check_map_l O Z gen bg em ck a (em a)).mpr rfl
  have real':=no_new_baire_of_bits Z ZE e real (no_new_subsets_ground_map Z real.1 dc space ult cc O gen pc order bg e
    (fun a t ck=>vp_checked_value Z O gen bg e ground ck))
  obtain ⟨T,tv⟩:=name_value_l (R:=L) (z:=P) (U:=G) nt
  obtain ⟨S,sv⟩:=name_value_l (R:=L) (z:=P) (U:=G) ns
  obtain ⟨B,bv⟩:=name_value_l (R:=L) (z:=P) (U:=G) nb
  have pair:=law G gen p0g e ground T S B tv sv bv
  obtain ⟨_,_,a,ah,af,ab,ax⟩:=pair.2.2.2 (e.map x) (e.mem.mpr xr)
  obtain ⟨a₀,ae⟩:=vp_no_new_hc Z ZE e real real' ah
  have aF:M.IsSetFunctionFromTo I a₀ w Y:=fn0_function_l K ((rq_fn_image_l Z ZE e.map e.inj e.full _ _ _).mpr (ae.symm ▸ fn0_of_function_l KE af))
  have aX:M.IsLeftFunctionProjection I x a₀ w w:=(vp_literal_left_projection_image Z ZE e).mpr (ae.symm ▸ ax)
  have lift {τ H V:M.Domain}(name:Name_d M P τ)(hf:M.IsSetFunctionFromTo I H F V)
      (read:∀t T,Rd_entry_d t T H→VpPureNodeTree Z w F X U P L b p0 τ t W T)
      {T:(extension_l M Z P L P G).Domain}(tv:Qval_d M P L P G τ T)
      (ab:Branch_d (e.map W) T (e.map a₀)):
      ∃q t C,Below_d M P L P q p∧KPair_d M q t C∧MathiasTree Z w F X U t C∧VpRowProjection Z w Y W H t x:=by
    obtain ⟨q,qg,qp,valid⟩:=vp_branch_condition Z O bp top gen bg pg e ground tv ab
    have q0:=O.2 q p p0 qp.1 pp p0P qp.2.2 p0p
    obtain ⟨t,C,pair,ct⟩:=(pc q).mp qp.1
    obtain ⟨T',tV,tT⟩:=hf.2.2 t ct.1
    have bT:=vp_local_branch_from_condition Z ⟨d,onto⟩ O bp top qp.1 q0 name pair ct (read t T' tT) valid
    exact ⟨q,t,C,qp,pair,ct,T',tT,a₀,aF,bT,aX⟩
  rcases ab with ab|ab
  · obtain ⟨q,t,C,qp,pair,ct,hit⟩:=lift nt tfn tread tv (ae.symm ▸ ab)
    exact ⟨q,t,C,qp,pair,ct,.inl hit⟩
  · obtain ⟨q,t,C,qp,pair,ct,hit⟩:=lift ns sfn sread sv (ae.symm ▸ ab)
    exact ⟨q,t,C,qp,pair,ct,.inr hit⟩

#print axioms vp_actual_pair_refines_to_rows
end UltimateL.HODSeat.RelativeDegree.Vopenka

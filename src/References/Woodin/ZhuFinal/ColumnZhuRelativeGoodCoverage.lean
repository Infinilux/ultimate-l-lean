import ColumnZhuLowerOrderCoverage
import ColumnOrdinalRealZFC
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6000000

/-- The exact finite coverage formula holds in the actual augmented
ordinal-real factor, on the cone of equality of the two real domains.
The old original S remains the source of the good order. -/
theorem zhu_relative_good_coverage {w R A S U y Λ P Q C F T NP one cr cd:M.Domain}
    (real:Baire_d J w R)(yr:M.mem y R)
    (ordS:∀a,M.mem a S→M.IsOrdinal a)(su:Seed (M:=M) S y U)
    (source:ZhuGoodOrderSource Z w R A NP one C F T cr cd)
    (frame:ZhuGlobalCertFrame Z w Λ P Q C cr cd)(words:Fseq_space_d J w C F)(tree:Tree_d F T)
    (same:∀r,M.mem r R→(RelLe S r y↔RelLe A r y))
    (pins:La_d U w∧La_d U Λ∧La_d U P∧La_d U Q∧La_d U C∧La_d U F∧La_d U T∧La_d U NP∧La_d U one):
    ∃s:Fin 9→(relativeModel Z U).Domain,
      (∀i,(s i).val=([w,NP,one,C,F,T,cr,cd,y]:List M.Domain).get i)∧
      ZhuOrderCoverage (la_model_zf_l U Z su.transitive) (s 0) (s 1) (s 2) (s 3) (s 4)
        (s 5) (s 6) (s 7) (s 8):=by
  let N:=relativeModel Z U
  let W:=la_model_zf_l U Z su.transitive
  let I:=kp_pair_l (ZF.modelsKP W)
  let j:=la_inner_l Z su.transitive
  let e:FullMap N M:=⟨Subtype.val,j.inj,j.full⟩
  obtain ⟨wh,lh,ph,qh,ch,fh,th,nph,oh⟩:=pins
  let w₀:N.Domain:=⟨w,wh⟩
  let Λ₀:N.Domain:=⟨Λ,lh⟩
  let P₀:N.Domain:=⟨P,ph⟩
  let Q₀:N.Domain:=⟨Q,qh⟩
  let C₀:N.Domain:=⟨C,ch⟩
  let F₀:N.Domain:=⟨F,fh⟩
  let T₀:N.Domain:=⟨T,th⟩
  let NP₀:N.Domain:=⟨NP,nph⟩
  let one₀:N.Domain:=⟨one,oh⟩
  let y₀:N.Domain:=⟨y,su.contains_right Z⟩
  have hw:N.IsOmega w₀:=la_omega_l U Z su.transitive real.1
  have Wc:N.Models ZFC:=ordinal_real_relative_zfc Z real.1 ordS
    (fn0_of_function_l K ((real.2 _).mp yr)) su
  have dc:Dc_d I w₀:=ZFC.dc_l I Wc hw
  obtain ⟨cr₀,cd₀,ecr,ecd,cf,fs,tt⟩:=
    zhu_lower_cert_frame W Z e (Λ:=Λ₀) (P:=P₀) (Q:=Q₀) (C:=C₀) (F:=F₀) (T:=T₀) hw frame words tree
  have yf:N.IsSetFunctionFromTo I y₀ w₀ w₀:=
    fn0_function_l (ZF.modelsKP W) ((rq_fn_image_l W Z e.map e.inj e.full w₀ w₀ y₀).mpr
      (fn0_of_function_l K ((real.2 _).mp yr)))
  obtain ⟨U₀,us⟩:=seed_exists Z A y
  obtain ⟨V,L,wo,vr,cover,sound⟩:=source y U₀ yr us
  have eq r (rr:M.mem r R):La_d U r↔La_d U₀ r:=
    ((rel_le_seed Z su).symm).trans ((same r rr).trans (rel_le_seed Z us))
  have low (r:N.Domain)(rf:Fn0_d w₀ w₀ r):M.mem (e.map r) V:=by
    have rr:M.mem (e.map r) R:=(real.2 _).mpr (fn0_function_l K ((rq_fn_image_l W Z e.map e.inj e.full w₀ w₀ r).mp rf))
    exact (vr _).mpr ⟨rr,(eq _ rr).mp r.property⟩
  have up r (rv:M.mem r V):∃s:N.Domain,e.map s=r:=
    ⟨⟨r,(eq r ((vr r).mp rv).1).mpr ((vr r).mp rv).2⟩,rfl⟩
  have cv:∀r,M.mem r V→∃a,ZhuGlobalCertRank Z (e.map w₀) (e.map NP₀) (e.map one₀) (e.map C₀)
      (e.map F₀) (e.map T₀) (e.map cr₀) (e.map cd₀) (e.map y₀) r a:=by
    rw [ecr,ecd]; exact cover
  have ss:∀r d,M.mem r R→M.mem d R→
      ZhuGlobalCertAt Z (e.map w₀) (e.map C₀) (e.map F₀) (e.map T₀) (e.map cr₀) (e.map cd₀) (e.map y₀) r d→
      M.mem r V∧∃a,M.IsWellOrderCollapseValue J L V r a∧ZhuDiagramRank Z (e.map w₀) (e.map NP₀) (e.map one₀) d a:=by
    rw [ecr,ecd]; exact sound
  have ok:=zhu_lower_order_coverage W Z e real hw dc cf fs tt yf wo (fun r rv=>((vr r).mp rv).1) low up cv ss
  let s:Fin 9→N.Domain:=fun i=>[w₀,NP₀,one₀,C₀,F₀,T₀,cr₀,cd₀,y₀].get i
  exact ⟨s,Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases ecr (Fin.cases ecd (Fin.cases rfl (fun i=>i.elim0))))))))),ok⟩

#print axioms zhu_relative_good_coverage
end UltimateL.RouteCol

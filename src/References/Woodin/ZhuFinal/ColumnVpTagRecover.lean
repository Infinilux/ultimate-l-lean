import ColumnVpTagImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem local_tag_recover {w R S x y U L H o b F A a : M.Domain}
    (real : Baire_d J w R) (xr : M.mem x R) (yr : M.mem y R)
    (clock : PlainClock Z w L H) (ow : M.mem o w) (bw : M.mem b w) (bo : b≠o)
    (seed : Seed (M:=M) S x U) (lu : La_d U L) (hu : La_d U H)
    (ff : M.IsSetFunctionFromTo J F R R) (xy : Rd_entry_d x y F)
    (graph : VpTagGraph (M:=M) w R L H o F A)
    (au : La_d U a)
    (trace : ∀r,M.mem r a ↔ M.mem r A∧M.mem r R∧La_d U r) :
    La_d U y := by
  let N := relativeModel Z U
  let W := la_model_zf_l U Z seed.transitive
  let I := kp_pair_l (ZF.modelsKP W)
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let w₀ : N.Domain := ⟨w,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive (real.1.isOrdinal K)⟩
  let L₀ : N.Domain := ⟨L,lu⟩
  let H₀ : N.Domain := ⟨H,hu⟩
  let x₀ : N.Domain := ⟨x,seed.contains_right Z⟩
  let o₀ : N.Domain := ⟨o,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive ((real.1.isOrdinal K).mem ow)⟩
  let a₀ : N.Domain := ⟨a,au⟩
  have clock₀ : PlainClock W w₀ L₀ H₀ := plain_clock_pull Z W e clock
  have xf₀ := fn0_function_l (ZF.modelsKP W) ((rq_fn_image_l W Z e.map e.inj e.full w₀ w₀ x₀).mpr
    (fn0_of_function_l K ((real.2 x).mp xr)))
  have yf := (real.2 y).mp yr
  have hit (n v : N.Domain) (nw : N.mem n w₀) (vw : N.mem v w₀) :
      Rd_entry_d n.val v.val y ↔ ∃ r,N.mem r a₀ ∧ VpDigitTag (M:=N) w₀ L₀ H₀ o₀ r x₀ n v := by
    constructor
    · intro nv
      obtain ⟨r,rf,tag⟩ := digit_tag_exists W clock₀ (show N.mem o₀ w₀ from ow) nw vw xf₀
      have rf' := ((real.2 r.val).mpr (fn0_function_l K
        ((rq_fn_image_l W Z e.map e.inj e.full w₀ w₀ r).mp rf)))
      have tag' := (digit_tag_image Z W e).mp tag
      have rA := (graph r.val).mpr ⟨rf',x,xr,n.val,nw,v.val,vw,y,yr,xy,nv,tag'⟩
      exact ⟨r,(trace r.val).mpr ⟨rA,rf',r.property⟩,tag⟩
    · rintro ⟨r,ra,tag⟩
      have tag' := (digit_tag_image Z W e).mp tag
      obtain ⟨rA,rr,_⟩ := (trace r.val).mp ra
      obtain ⟨_,x',xr',n',nw',v',vw',y',yr',xy',nv',tag₂⟩ := (graph r.val).mp rA
      have eqs := digit_tag_injective Z clock ow bw bo ((real.2 r.val).mp rr) ((real.2 x).mp xr)
        ((real.2 x').mp xr') tag' tag₂
      have ex : x=x' := eqs.1
      have en : n.val=n' := eqs.2.1
      have ev : v.val=v' := eqs.2.2
      have ey : y=y' := ff.1.2 x y y' xy (ex.symm ▸ xy')
      exact en.symm ▸ ev.symm ▸ ey.symm ▸ nv'
  obtainₛ (point) g,gf,gr := ⟪n∈w₀ ↦ v∈w₀ | ∃r∈a₀,VpDigitTag(w₀,L₀,H₀,o₀,r,x₀,n,v)⟫ using I
  case value =>
    intro n nw
    obtain ⟨v,vw,nv⟩ := yf.2.2 n.val nw
    obtain ⟨v',vw',eq⟩ := (e.full w₀ v).mp vw
    have ev : v'.val=v := eq
    refine ⟨v',vw',(hit n v' nw vw').mp (ev.symm ▸ nv),?_⟩
    rintro z ⟨r,ra,tag⟩
    have zv : Rd_entry_d n.val z.val y := (hit n z nw (by
      have tag' := (digit_tag_image Z W e).mp tag
      obtain ⟨rA,rr,_⟩ := (trace r.val).mp ra
      obtain ⟨_,x',xr',n',nw',v',vw',y',yr',xy',nv',tag₂⟩ := (graph r.val).mp rA
      have eqs := digit_tag_injective Z clock ow bw bo ((real.2 r.val).mp rr) ((real.2 x).mp xr)
        ((real.2 x').mp xr') tag' tag₂
      have ez : z.val=v' := eqs.2.2
      change M.mem z.val w
      exact ez.symm ▸ vw')).mpr ⟨r,ra,tag⟩
    exact Subtype.ext (ev.trans (yf.1.2 n.val v z.val nv zv))
  have gF := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full gf
  have ent (n v : N.Domain) : Rd_entry_d n v g ↔ Rd_entry_d n.val v.val g.val :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 n v g
  have same : g.val=y := by
    apply (fn0_of_function_l K gF).ext_l Z.1 (fn0_of_function_l K yf)
    intro n nw
    obtain ⟨n',nw',rfl⟩ := (e.full w₀ n).mp nw
    obtain ⟨v',vw',nv⟩ := gf.2.2 n' nw'
    exact ⟨v'.val,(ent n' v').mp nv,(hit n' v' nw' vw').mpr ((gr n' v').mp nv).2⟩
  exact same ▸ g.property

#print axioms local_tag_recover
end UltimateL.RouteCol

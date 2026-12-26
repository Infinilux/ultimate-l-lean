import ColumnCollapseNameInLa
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {W M : Structure.{0}} (ZW : W.Models ZF) (Z : M.Models ZF) (e : FullMap W M)
local_alias "K" => ZF.modelsKP ZW
local_alias "I" => kp_pair_l K
local_alias "K'" => ZF.modelsKP Z
set_option maxHeartbeats 1200000

include Z in
/-- The entire actual collapse extension of L(S,d) is L(S,r) for the
one real flattening its generic enumeration. Every old name support
and the exact filter is in the latter model, so true set-recursive
valuation reconstructs each extension element. -/
theorem vp_generic_collapse_real_generator {w S d U₀ P L : W.Domain}
    (hw : W.IsOmega w) (old : Baire_d I w d)
    (seed₀ : Seed (M:=W) S d U₀) (all : ∀y : W.Domain,La_d U₀ y)
    (ord : ∀a,M.IsOrdinal a→∃b,W.IsOrdinal b∧e.map b=a)
    {H : M.Domain} (_O : Cond_order_d W P L P)
    (hH : M.MemberSubset H (e.map P))
    (gen : Generic_d W P L P (fun p=>M.mem (e.map p) H))
    (space : Fseq_space_d I w d P)
    (order : ∀p q,Rd_entry_d p q L↔W.mem p P∧W.mem q P∧W.MemberSubset q p)
    (inh : ∃x,W.mem x d)
    (ZE : (extension_l W ZW P L P (fun p=>M.mem (e.map p) H)).Models ZF)
    (k : FullMap W (extension_l W ZW P L P (fun p=>M.mem (e.map p) H)))
    (j : FullMap (extension_l W ZW P L P (fun p=>M.mem (e.map p) H)) M)
    (align : ∀a,j.map (k.map a)=e.map a)
    (law : ∀a,ActualQValue ZW e P L P H a (j.map a))
    {g : (extension_l W ZW P L P (fun p=>M.mem (e.map p) H)).Domain}
    (gf : (extension_l W ZW P L P (fun p=>M.mem (e.map p) H)).IsSetFunctionFromTo
      (kp_pair_l (ZF.modelsKP ZE)) g (k.map w) (k.map d))
    (go : (extension_l W ZW P L P (fun p=>M.mem (e.map p) H)).IsSetSurjectiveOnto
      (kp_pair_l (ZF.modelsKP ZE)) g (k.map w) (k.map d))
    (graph : ∀i y,Rd_entry_d i y g↔∃p,M.mem (e.map p) H∧∃a c,Rd_entry_d a c p∧k.map a=i∧k.map c=y) :
    let E := extension_l W ZW P L P (fun p=>M.mem (e.map p) H)
    ∃r U,Fn0_d (k.map w) (k.map w) r∧Seed (M:=E) (k.map S) r U∧∀x:E.Domain,La_d U x := by
  let E := extension_l W ZW P L P (fun p=>M.mem (e.map p) H)
  let KE := ZF.modelsKP ZE
  let J := kp_pair_l KE
  have hw' := image_omega_kp_l k.map k.inj k.full ZW KE hw
  have reals y (yd : E.mem y (k.map d)) : Fn0_d (k.map w) (k.map w) y := by
    obtain ⟨a,ad,rfl⟩ := (k.full d y).mp yd
    exact fn0_of_function_l KE (image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) k.map k.inj k.full ((old.2 a).mp ad))
  obtain ⟨r,U,rf,seed,gU,dU⟩ := vp_flatten_constructible_family ZE hw' (fn0_of_function_l KE gf) go reals
  have fj a (oa : M.IsOrdinal a) : ∃b,E.IsOrdinal b∧j.map b=a := by
    obtain ⟨c,oc,ca⟩ := ord a oa
    exact ⟨k.map c,(image_ordinal_kp_iff_l k.map k.inj k.full K KE).mp oc,(align c).trans ca⟩
  let im : Im_d j.map := ⟨j.inj,j.full,fun a oa=>(fj a oa).imp (fun b h=>h.2)⟩
  let em : Im_d e.map := ⟨e.inj,e.full,fun a oa=>(ord a oa).imp (fun b h=>h.2)⟩
  have seedM : Seed (M:=M) (e.map S) (j.map r) (j.map U) := (align S) ▸ seed.image Z ZE im
  have gd : La_d (j.map U) (e.map d) := (align d) ▸ vp_la_image ZE Z j dU
  have gg : La_d (j.map U) (j.map g) := vp_la_image ZE Z j gU
  let C := relativeModel Z (j.map U)
  let ZC := la_model_zf_l (j.map U) Z seedM.transitive
  let u : FullMap C M := ⟨Subtype.val,(la_inner_l Z seedM.transitive).inj,(la_inner_l Z seedM.transitive).full⟩
  have co a (oa : M.IsOrdinal a) : ∃b,C.IsOrdinal b∧u.map b=a := by
    let b : C.Domain := ⟨a,la_ordinal_l (j.map U) (ZF.models_kpi_l Z) seedM.transitive oa⟩
    exact ⟨b,(image_ordinal_kp_iff_l u.map u.inj u.full (ZF.modelsKP ZC) K').mpr oa,rfl⟩
  have ground a : La_d (j.map U) (e.map a) := by
    let s : C.Domain := ⟨e.map S,seedM.contains_left Z⟩
    let d' : C.Domain := ⟨e.map d,gd⟩
    obtain ⟨z,eq⟩ := vp_la_full_capture ZC Z u (seed₀.image Z ZW em) co (a:=s) (b:=d') rfl rfl
      (vp_la_image ZW Z e (all a))
    exact eq ▸ z.property
  have filter (p : W.Domain) (pp : W.mem p P) : M.mem (e.map p) H↔M.MemberSubset (e.map p) (j.map g) := by
    have r := vp_fseq_filter_read ZW ZE k hw space order gen inh gf graph p pp
    exact r.trans ((image_subset_iff_l j.map j.inj j.full (a:=k.map p) (b:=g)).symm.trans
      ⟨fun h=>(align p) ▸ h,fun h=>(align p).symm ▸ h⟩)
  have lawH p : M.mem p H↔M.mem p (e.map P)∧M.MemberSubset p (j.map g) := by
    constructor
    · intro ph
      have pP := hH p ph
      obtain ⟨q,qp,rfl⟩ := (e.full P p).mp pP
      exact ⟨pP,(filter q qp).mp ph⟩
    · rintro ⟨pP,sub⟩
      obtain ⟨q,qp,rfl⟩ := (e.full P p).mp pP
      exact (filter q qp).mpr sub
  have hL := vp_generic_filter_in_la Z seedM.transitive (ground P) gg lawH
  have output (y : E.Domain) : La_d (j.map U) (j.map y) := by
    obtain ⟨t,T,R,V,F,ty,ts,supp,edges,ev,hit⟩ := law y
    exact vp_nv_value_in_la Z seedM.transitive hL (ground T) (ground t) (e.mem.mpr ts) edges ev hit
  refine ⟨r,U,rf,seed,?_⟩
  intro y
  obtain ⟨α,V,lev,yV⟩ := output y
  obtain ⟨a,oa,ea⟩ := fj α lev.1
  obtain ⟨B,Ba⟩ := ja_value_exists_l U (ZF.models_kpi_l ZE) a
  have img := ja_value_image_l j.map j.inj j.full Ba
  have eq := ja_value_unique_l (j.map U) (ZF.models_kpi_l Z) (ea ▸ img) lev.2
  exact ⟨a,B,⟨oa,Ba⟩,j.mem.mp (eq.symm ▸ yV)⟩

#print axioms vp_generic_collapse_real_generator
end UltimateL.RouteCol


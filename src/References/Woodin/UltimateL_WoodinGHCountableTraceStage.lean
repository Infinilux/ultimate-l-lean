import UltimateL_WoodinGHTraceStageTree
import UltimateL_WoodinNumberIndexedClosure

/-! Countable stage union without a sequence in the trace model. The outer
ZFC model supplies the omega-indexed codes. Each subset of the common
carrier is individually in L(Gamma,R); a real surjection onto the carrier is
shared. Pull back before taking union, use ambient UB closure, push forward.
No internal enumeration of the stages and no internal choice are used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse

variable {M : Structure.{0}}
private theorem pullEx (Z : M.Models ZF) (R f A : M.Domain) :
    ∃ B, ∀ x, M.mem x B ↔ M.mem x R ∧ ∃ y, M.mem y A ∧ Rd_entry_d x y f := by
  obtainₛ B,read := ⟪x ∈ R | ∃ y ∈ A, rd_entry0_sat_l(x,y,f)⟫
  exact ⟨B,read⟩

private theorem pullIn (Z : M.Models ZF) {R f S X B Γ : M.Domain}
    (t : Seed (M:=M) Γ R S) (nf : La_d S f) (ax : La_d S X)
    (rd : ∀ x, M.mem x B ↔ M.mem x R ∧ ∃ y, M.mem y X ∧ Rd_entry_d x y f) :
    La_d S B := by
  let W := la_model_zf_l S Z t.transitive
  let L := relativeModel Z S
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let fi : L.Domain := ⟨f,nf⟩
  let a : L.Domain := ⟨X,ax⟩
  let r := t.real Z
  obtain ⟨Y,iy⟩ := pullEx W r fi a
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  suffices eq : Y.val=B from eq ▸ Y.property
  apply Z.1.eq_of_same_members
  intro x
  constructor
  · intro xy
    obtain ⟨u,uy,rfl⟩ := (e.full Y x).mp xy
    obtain ⟨ur,b,ba,ub⟩ := (iy u).mp uy
    exact (rd u.val).mpr ⟨ur,b.val,ba,(edge u b fi).mp ub⟩
  · intro xb
    obtain ⟨xr,b,ba,xb⟩ := (rd x).mp xb
    obtain ⟨u,ur,rfl⟩ := (e.full r x).mp xr
    obtain ⟨v,va,rfl⟩ := (e.full a b).mp ba
    exact e.mem.mpr ((iy u).mpr ⟨ur,v,va,(edge u v fi).mpr xb⟩)

private set_predicate PullStage / pullStage_m (R f H i B) in M :=
  ⟪∃ A, rd_entry0_sat_l(i,A,H) ∧
    ∀ x, x ∈ B ↔ x ∈ R ∧ (∃ y ∈ A, rd_entry0_sat_l(x,y,f))⟫

set_option maxHeartbeats 1500000 in
theorem gh_trace_countable_stage_union (C : M.Models ZFC) {R Γ S ω F Y H T f : M.Domain}
    (real : Baire_d (pairs C) ω R) (top : TopGamma (M:=M) ω R Γ)
    (trace : Trace (M:=M) R Γ) (t : Seed (M:=M) Γ R S)
    (named : La_d S f) (nf : La_d S F)
    (fn : M.IsSetFunctionFromTo (pairs C) f R F)
    (onto : ∀ y, M.mem y F → ∃ x, M.mem x R ∧ Rd_entry_d x y f)
    (family : Fn0_d ω Y H) (stage : ∀ i A, Rd_entry_d i A H → La_d S A)
    (sub : M.MemberSubset T F)
    (union : ∀ z, M.mem z T ↔ ∃ i A, Rd_entry_d i A H ∧ M.mem z A) :
    La_d S T := by
  let Z := ZFC.models_zf_l C
  let J := pairs C
  let k := ZF.modelsKP Z
  have hg (B) : M.mem B Γ ↔ M.MemberSubset B R ∧ La_d S B := by
    obtain ⟨p,U,pr,tc,law⟩ := trace
    let u : Seed (M:=M) Γ R U := ⟨p,fun z => (pr z).trans or_comm,tc⟩
    obtain rfl := t.unique Z u
    exact law B
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z R
  obtainₛ G, gf, rows := ⟪i ∈ ω ↦ B ∈ P | PullStage(R,f,H,i,B)⟫ using J
  case total =>
    intro i iw
    obtain ⟨A,_,iA⟩ := family.2.1 i iw
    obtain ⟨B,b⟩ := pullEx Z R f A
    exact ⟨B,A,iA,b⟩
  case unique =>
    rintro i iw B D ⟨A,iA,rb⟩ ⟨A',ia',rd⟩
    obtain rfl := (fn0_function_l k family).1.2 i A A' iA ia'
    exact Z.1.eq_of_same_members B D (fun x => (rb x).trans (rd x).symm)
  case bound =>
    rintro i B iw ⟨A,iA,rd⟩
    exact (power B).mpr fun x xb => ((rd x).mp xb).1
  have gu : ∀ i B, Rd_entry_d i B G → UniversalBaire (M:=M) ω R B := by
    intro i B ib
    obtain ⟨_,A,iA,rd⟩ := (rows i B).mp ib
    exact ((top B).mp ((hg B).mpr ⟨fun x xb => ((rd x).mp xb).1,
      pullIn Z t named (stage i A iA) rd⟩)).2
  obtain ⟨E,ea⟩ := pullEx Z R f T
  have eu : UniversalBaire (M:=M) ω R E := by
    apply ub_countable_union_of_graph C real.1 (fn0_of_function_l k gf) gu
    intro x
    constructor
    · intro xe
      obtain ⟨xr,v,vt,xv⟩ := (ea x).mp xe
      obtain ⟨i,A,iA,va⟩ := (union v).mp vt
      obtain ⟨B,_,ib⟩ := gf.2.2 i ((family.bound_l iA).1)
      obtain ⟨_,A',ia',br⟩ := (rows i B).mp ib
      obtain rfl := (fn0_function_l k family).1.2 i A A' iA ia'
      exact ⟨i,B,ib,(br x).mpr ⟨xr,v,va,xv⟩⟩
    · rintro ⟨i,B,ib,xb⟩
      obtain ⟨_,A,iA,br⟩ := (rows i B).mp ib
      obtain ⟨xr,v,va,xv⟩ := (br x).mp xb
      exact (ea x).mpr ⟨xr,v,(union v).mpr ⟨i,A,iA,va⟩,xv⟩
  have eR : M.MemberSubset E R := fun x xe => ((ea x).mp xe).1
  have es := ((hg E).mp ((top E).mpr ⟨eR,eu⟩)).2
  let W := la_model_zf_l S Z t.transitive
  let L := relativeModel Z S
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let a : L.Domain := ⟨E,es⟩
  let fi : L.Domain := ⟨f,named⟩
  let carrier : L.Domain := ⟨F,nf⟩
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  obtainₛ B,rd := ⟪y ∈ carrier | ∃ x ∈ a, rd_entry0_sat_l(x,y,fi)⟫
  suffices eq : B.val=T from eq ▸ B.property
  apply Z.1.eq_of_same_members
  intro y
  constructor
  · intro yb
    obtain ⟨b,bB,rfl⟩ := (e.full B y).mp yb
    obtain ⟨_,x,xa,xb⟩ := (rd b).mp bB
    obtain ⟨_,v,vt,xv⟩ := (ea x.val).mp xa
    obtain rfl : v=b.val := fn.1.2 _ _ _ xv ((edge x b fi).mp xb)
    exact vt
  · intro yt
    obtain ⟨b,bc,rfl⟩ := (e.full carrier y).mp (sub y yt)
    obtain ⟨x,xr,xb⟩ := onto b.val bc
    have xE := (ea x).mpr ⟨xr,b.val,yt,xb⟩
    obtain ⟨u,ua,rfl⟩ := (e.full a x).mp xE
    exact e.mem.mpr ((rd b).mpr ⟨bc,u,ua,(edge u b fi).mpr xb⟩)

theorem gh_trace_countable_stage_fixed (C : M.Models ZFC) {w R Γ x E S α Q F T : M.Domain}
    (real : Baire_d (pairs C) w R) (top : TopGamma (M:=M) w R Γ) (trace : Trace (M:=M) R Γ)
    (xr : M.mem x R) {n} {u : Fin n → M.Domain} (ord : ∀ i, M.IsOrdinal (u i)) (p : Rt_form_m (n+1))
    (uniq : ∀ y, M.mem y R → ∀ D, M.MemberSubset D R → Rt_truth_d D R p (Fin.cases y u) → y=x)
    (yes : Rt_truth_d E R p (Fin.cases x u)) (er : M.MemberSubset E R)
    (op : M.IsOrdinal α) (prod : M.IsCartesianProduct (pairs C) Q w α)
    (fs : Fseq_space_d (pairs C) w Q F) (tree : Tree_d (M:=M) F T)
    (proj : ∀ y, M.mem y R → (Tp_projection_d (pairs C) w w Q F T y ↔ M.mem y E))
    (t : Seed (M:=M) Γ R S)
    {H Y f : M.Domain} (named : La_d S f) (nf : La_d S F)
    (fn : M.IsSetFunctionFromTo (pairs C) f R F)
    (onto : ∀ y, M.mem y F → ∃ z, M.mem z R ∧ Rd_entry_d z y f)
    (family : Fn0_d w Y H) (stage : ∀ i A, Rd_entry_d i A H → La_d S A)
    (nodes : ∀ z, M.mem z T ↔ ∃ i A, Rd_entry_d i A H ∧ M.mem z A) :
    GhFixedPass C w R x := by
  let W := ZFC.models_zf_l C
  have ts := gh_trace_countable_stage_union C real top trace t named nf fn onto family stage tree.1 nodes
  have es := gh_named_ordinal_projection_in_seed W real t op prod fs tree ts er proj
  obtain ⟨a,U,pa,tc,law⟩ := trace
  have tu : Seed (M:=M) Γ R U := ⟨a,fun z => (pa z).trans or_comm,tc⟩
  have eq := t.unique W tu
  have eg := (law E).mpr ⟨er,eq ▸ es⟩
  obtain ⟨V,s⟩ := seed_exists W E R
  apply gh_fixed_of_capture C real top ⟨a,U,pa,tc,law⟩ xr
  exact (capture_iff_od W real xr).mpr ⟨E,V,eg,s,
    gh_sigma_singleton_in_seed W real s xr ord p uniq er yes (s.contains_left W)⟩

#print axioms gh_trace_countable_stage_union
#print axioms gh_trace_countable_stage_fixed
end UltimateL.Intro.RankMarker

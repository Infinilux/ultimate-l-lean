import UltimateL_TailCoordinate

/-! # The last coordinate collapses a checked cardinal over the old stage -/
namespace UltimateL.Sealing.Levy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω κ β K P U K₀ B S : M.Domain}

variable (hw : M.IsOmega ω) (high : Levy Z ω β K P U) (tail : OrdinaryTail K₀ P B S)
    (kb : M.mem κ β) (outside : ∀ n x, KPair_d M x κ n → ¬ M.mem x K₀)
    (ob : M.IsOrdinal β) (wk : M.mem ω κ)
    {N : Structure.{u}} (ZN : N.Models ZF) (i : FullMap M N)
    {G : N.Domain → Prop} (g : Generic_d N (i.map B) (i.map S) (i.map B) G)

include hw high tail kb outside ob wk ZN g in
theorem coordinate_hits :
    (∀ n, M.mem n ω → ∃ p y, G (i.map p) ∧ M.mem y κ ∧ Cell κ n y p) ∧
    (∀ y, M.mem y κ → ∃ p n, G (i.map p) ∧ M.mem n ω ∧ Cell κ n y p) := by
  obtain ⟨input,output⟩ := tail_dense C hw high tail kb outside ob wk
  have pick (D : M.Domain)
      (dense : ∀ p, M.mem p B → ∃ q, M.mem q B ∧ Entry_d M q p S ∧ M.mem q D) :
      ∃ q, G (i.map q) ∧ M.mem q D := by
    obtain ⟨a,ha⟩ := g.inhabited
    have d : Dense_d N (i.map B) (i.map S) (i.map B) (fun x => N.mem x (i.map D)) a := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := (i.full _ _).mp hx.1
      obtain ⟨q,hq,qp,hit⟩ := dense p hp
      exact ⟨i.map q,⟨i.mem.mpr hq,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) B (i.inj eq ▸ hq),
        (image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1 _ _ _).mp qp⟩,
        i.mem.mpr hit⟩
    obtain ⟨x,hx,xd⟩ := g.meets a ha (i.map D) d
    obtain ⟨q,hq,rfl⟩ := (i.full _ _).mp xd
    exact ⟨q,hx,hq⟩
  let zf := Z
  constructor
  · intro n hn
    obtainₛ D,law := ⟪p ∈ B | ∃ y ∈ κ, Cell(κ,n,y,p)⟫
    obtain ⟨q,gq,qd⟩ := pick D (fun p hp => by
      obtain ⟨q,hq,qp,hit⟩ := input n hn p hp
      exact ⟨q,hq,qp,(law q).mpr ⟨hq,hit⟩⟩)
    obtain ⟨_,y,hy,edge⟩ := (law _).mp qd
    exact ⟨q,y,gq,hy,edge⟩
  · intro y hy
    obtainₛ D,law := ⟪p ∈ B | ∃ n ∈ ω, Cell(κ,n,y,p)⟫
    obtain ⟨q,gq,qd⟩ := pick D (fun p hp => by
      obtain ⟨q,hq,qp,hit⟩ := output y hy p hp
      exact ⟨q,hq,qp,(law q).mpr ⟨hq,hit⟩⟩)
    obtain ⟨_,n,hn,edge⟩ := (law _).mp qd
    exact ⟨q,n,gq,hn,edge⟩

local_alias "F" => extension_l N ZN (i.map B) (i.map S) (i.map B) G
local_alias "o" => image_cond_order_l (ZF.modelsKP Z) ZN.1 i.map i.inj i.full (tail.poset C)
local_alias "ZF₁" => preserves_zf_l o ZN g
local_alias "J" => kp_pair_l (ZF.modelsKP ZF₁)

include hw high tail kb outside ob wk g in
theorem coordinate_surjection (j : FullMap N F)
    (ck : ∀ x, Gval_d N (i.map B) (i.map S) (i.map B) G x (j.map x)) :
    ∃ f, F.IsSetFunctionFromTo J f (j.map (i.map ω)) (j.map (i.map κ)) ∧
      F.IsSetSurjectiveOnto J f (j.map (i.map ω)) (j.map (i.map κ)) := by
  let zf := ZF₁
  let e := i.composed j
  let W := e.map ω
  let A := e.map κ
  obtain ⟨H,read,_⟩ := g.value_set_l ZN o j.map ck
  have filter (v) : F.mem v H ↔ ∃ p, G (i.map p) ∧ e.map p = v := by
    apply (read v).trans
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨p,_,rfl⟩ := (i.full _ _).mp (g.proper _ hq).1
      exact ⟨p,hq,rfl⟩
    · exact fun ⟨p,hp,eq⟩ => ⟨_,hp,eq⟩
  obtain ⟨input,output⟩ := coordinate_hits C hw high tail kb outside ob wk ZN i g
  obtainₛ (point) f,fn,law := ⟪n ∈ W ↦ y ∈ A | y ∈ A ∧ ∃ p ∈ H, Cell(A,n,y,p)⟫ using J
  case total =>
    intro x hx
    obtain ⟨n,hn,rfl⟩ := (e.full _ _).mp hx
    obtain ⟨p,y,hp,hy,hit⟩ := input n hn
    exact ⟨_,e.mem.mpr hy,e.map p,(filter _).mpr ⟨p,hp,rfl⟩,cell_image Z zf e hit⟩
  case unique =>
    rintro n hn y z ⟨hy,p,hp,cell⟩ ⟨hz,q,hq,cell'⟩
    obtain ⟨n₀,_,rfl⟩ := (e.full _ _).mp hn
    obtain ⟨u,_,rfl⟩ := (e.full _ _).mp hy
    obtain ⟨v,_,rfl⟩ := (e.full _ _).mp hz
    obtain ⟨p₀,gp,rfl⟩ := (filter _).mp hp
    obtain ⟨q₀,gq,rfl⟩ := (filter _).mp hq
    obtain ⟨r,gr,rp,rq⟩ := g.directed _ _ gp gq
    obtain ⟨r₀,hr,rfl⟩ := (i.full _ _).mp (g.proper _ gr).1
    have edge := image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
    have sub := ((tail.order _ _).mp ((edge _ _ _).mpr rp)).2.2
    have sub' := ((tail.order _ _).mp ((edge _ _ _).mpr rq)).2.2
    obtain ⟨x,k,b,xb,hb⟩ := cell_pull Z zf e cell
    obtain ⟨x',k',d,xd,hd⟩ := cell_pull Z zf e cell'
    obtain rfl := kpair_unique_l M Z.1 k k'
    have fn := ((high.conditions r₀).mp ((tail.conditions _).mp hr).1).1
    exact congrArg e.map (fn.1.1.2 _ _ _ ⟨b,xb,sub _ hb⟩ ⟨d,xd,sub' _ hd⟩)
  refine ⟨f,fn,?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := (e.full κ _).mp hy
  obtain ⟨p,n,hp,hn,hit⟩ := output z hz
  exact ⟨e.map n,e.mem.mpr hn,(law _ _).mpr ⟨e.mem.mpr hn,e.mem.mpr hz,e.map p,
    (filter _).mpr ⟨p,hp,rfl⟩,cell_image Z zf e hit⟩⟩


section Truth
variable {A : Structure.{u}} (za : A.Models ZF) {T R X Y b : A.Domain}
    (ord : Cond_order_d A T R T) {H : A.Domain → Prop} (gen : Generic_d A T R T H)
local_alias "D" => extension_l A za T R T H
local_alias "ID" => kp_pair_l (ZF.modelsKP (preserves_zf_l ord za gen))

theorem collapse_at_condition (hb : H b) (top : ∀ q, A.mem q T → Entry_d A q b R)
    (k : FullMap A D) (ck : ∀ x, Gval_d A T R T H x (k.map x))
    {f : D.Domain} (fn : D.IsSetFunctionFromTo ID f (k.map X) (k.map Y))
    (surj : D.IsSetSurjectiveOnto ID f (k.map X) (k.map Y)) :
    ∃ p, H p ∧ Collapses_d T R T p X Y := by
  have bt := (gen.proper b hb).1
  obtain ⟨s,cs,ns,_⟩ := zf_check_l A za bt X
  obtain ⟨t,ct,nt,_⟩ := zf_check_l A za bt Y
  have val (x m) (h : Check_d A b x m) (nm : Name_d A T m) : Qval_d A T R T H m (k.map x) := by
    obtain ⟨v,hv⟩ := name_value_l (R := R) (z := T) (U := H) nm
    exact ((ck x).unique_l ord za gen ⟨b,m,hb,h,hv⟩).symm ▸ hv
  let ρ : Env A 2 := ⟨Fin.cases s (fun _ => t),fun _ => t⟩
  let η : Env D 2 := ⟨Fin.cases (k.map X) (fun _ => k.map Y),fun _ => k.map Y⟩
  have vals : Env_val_d za ρ η := by
    intro v
    cases v with
    | free _ => exact val Y t ct nt
    | bound i => exact Fin.cases (val X s cs ns) (fun _ => val Y t ct nt) i
  have sat : Formula.satisfies η (.existsE coll_surj_s.code.erase) := by
    apply (Formula.satisfies_exists_iff η coll_surj_s.code.erase).mpr
    refine ⟨f,(Formula.satisfies_conj_iff (η.push f) fn_body_m onto_body_m).mpr ⟨?_,?_⟩⟩
    · exact (Formula.satisfies_isFunctionFromTo_iff ID (extension_ext_l ord za gen)
        (η.push f) .newest (.bound 1) (.bound 2)).mpr fn
    · exact (Formula.satisfies_isSurjectiveOnto_iff ID (η.push f) .newest (.bound 1) (.bound 2)).mpr surj
  obtain ⟨p,hp,force⟩ := (forcing_truth_l ord za gen (.existsE coll_surj_s.code.erase)
    coll_surj_s.code.closed ρ η vals).mpr sat
  exact ⟨p,hp,b,s,t,bt,top p (gen.proper p hp).1,cs,ct,force⟩
end Truth

end UltimateL.Sealing.Levy

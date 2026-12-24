import UltimateL_WoodinGHSteelFreshQueryTransport
import UBScalePositiveFactor
import YesMetaZFC.SetTheory.Stationary.CountableSharpAbsoluteness

/-! Arbitrary closed query decision through the actual small dense
quotient of a reflected shell.  The finite row may contain reals first
introduced by the lower generic. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.HODSeat.UBScaleSource
universe u
variable {M : Structure.{u}}

noncomputable def GhSteelCheckedTop {n : Nat} (χ : Formula 1 (n+11))
    (P R o r : M.Domain) (params : Fin (n+10) → M.Domain) : Prop :=
  ∃ names : Fin (n+10) → M.Domain,
    (∀ i, Check_d M o (params i) (names i)) ∧
    Forces_d M P R P χ ⟨Fin.cases r names,fun _ => r⟩ o

theorem gh_steel_checked_top_truth {n : Nat} (Z : M.Models ZF)
    {w A W P R o r : M.Domain}
    (hw : M.IsOmega w) (fa : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) A w W)
    (prod : Fp_product_d Z w A P R) (name : Rp_name_d Z w A P r)
    (empty : ∀ x, ¬ M.mem x o)
    (χ : Formula 1 (n+11)) (cl : χ.FreeClosed) (params : Fin (n+10) → M.Domain)
    {G} (g : Generic_d M P R P G)
    (e : M.Domain → (extension_l M Z P R P G).Domain)
    (ck : ∀ a, Gval_d M P R P G a (e a))
    {Rstar} (val : Qval_d M P R P G r Rstar) :
    GhSteelCheckedTop χ P R o r params ↔
      Formula.satisfies (ghSteelCase1CheckedEnv Rstar e params) χ := by
  let O := prod.order_l Z
  have io := (prod.empty_top_l Z hw empty).1
  obtain ⟨q,hq⟩ := g.inhabited
  have go := g.upward q o hq io ((prod.empty_top_l Z hw empty).2 q (g.proper q hq).1)
  obtain ⟨j,jck,_,_⟩ := check_map_l O Z g go
  have move (names : Fin (n+10) → M.Domain)
      (cn : ∀ i, Check_d M o (params i) (names i)) :=
    name.top_truth_l Z hw fa.1 prod empty g χ cl
      (⟨Fin.cases r names,fun _ => r⟩ : Env M (n+11))
      (Fin.cases (.inl rfl) (fun i => .inr ⟨params i,cn i⟩))
      (ghSteelCase1CheckedEnv Rstar e params) (Fin.cases val (fun i => by
        change Qval_d M P R P G (names i) (e (params i))
        rw [← (gval_check_map_l O Z g go j jck (params i) (e (params i))).mp (ck (params i))]
        exact jck (params i) (names i) (cn i)))
  constructor
  · rintro ⟨names,cn,h⟩
    exact (move names cn).mp h
  · intro h
    have names (i : Fin (n+10)) : ∃ t, Check_d M o (params i) t := by
      obtain ⟨t,ct,_,_⟩ := zf_check_l M Z io (params i)
      exact ⟨t,ct⟩
    obtain ⟨ns,cn⟩ := Classical.axiomOfChoice names
    exact ⟨ns,cn,(move ns cn).mpr h⟩

section Iso
variable {N : Structure.{u}} (Z : M.Models ZF) (ZN : N.Models ZF)
    (f : M.Domain → N.Domain) (onto : Function.Surjective f)
    (mem : ∀ a b, M.mem a b ↔ N.mem (f a) (f b))

include Z ZN onto mem in
theorem gh_steel_check_iso {o a t : M.Domain} :
    Check_d M o a t ↔ Check_d N (f o) (f a) (f t) := by
  let ψ := check_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  let ρ : Env M 3 := ⟨fun i => [o,a,t].get i,fun _ => o⟩
  exact (check_sat_l M Z.1 ρ ..).symm.trans
    ((formula_image_l f onto mem ψ ρ).trans (check_sat_l N ZN.1 (image_env_l f ρ) ..))

include Z ZN onto mem in
theorem gh_steel_force_checked_iso {n : Nat} (χ : Formula 1 (n+11)) (cl : χ.FreeClosed)
    (P R o r : M.Domain) (names : Fin (n+10) → M.Domain) :
    Forces_d M P R P χ ⟨Fin.cases r names,fun _ => r⟩ o ↔
      Forces_d N (f P) (f R) (f P) χ ⟨Fin.cases (f r) (f ∘ names),fun _ => f r⟩ (f o) := by
  let ρ : Env M (n+14) := ⟨
    fun i => if hi : i.val < 4 then [P,R,o,r].get ⟨i.val,hi⟩
      else names ⟨i.val-4,by omega⟩, fun _ => r⟩
  let v : Fin (n+11) → Term (n+14) := Fin.cases (.bound 3) (fun i => .bound ⟨i.val+4,by omega⟩)
  let ψ := force_at_m χ v (.bound 0) (.bound 1) (.bound 0) (.bound 2)
  have eval (i : Fin (n+10)) : (v i.succ).eval ρ = names i := by
    change (if h : i.val+4 < 4 then [P,R,o,r].get ⟨i.val+4,h⟩
      else names ⟨i.val+4-4,by omega⟩) = names i
    rw [dite_eq_right (show ¬ i.val+4 < 4 by omega)]
    congr 1
  let word : Fin (n+11) → M.Domain := Fin.cases r names
  let moved : Fin (n+11) → N.Domain := Fin.cases (f r) (f ∘ names)
  have ex (i : Fin (n+11)) : (v i).eval ρ = word i := by
    refine Fin.cases (motive := fun t => (v t).eval ρ = word t) rfl ?_ i
    exact eval
  have ey (i : Fin (n+11)) : (v i).eval (image_env_l f ρ) = moved i := by
    refine Fin.cases (motive := fun t => (v t).eval (image_env_l f ρ) = moved t) rfl ?_ i
    intro j
    change f ((v j.succ).eval ρ) = f (names j)
    exact congrArg f (eval j)
  have left : Formula.satisfies ρ ψ ↔ Forces_d M P R P χ ⟨Fin.cases r names,fun _ => r⟩ o :=
    (force_at_sat_l χ ρ v (.bound 0) (.bound 1) (.bound 0) (.bound 2)).trans
      (forces_env_l Z.1 χ cl _ _ ex _)
  have right : Formula.satisfies (image_env_l f ρ) ψ ↔
      Forces_d N (f P) (f R) (f P) χ ⟨Fin.cases (f r) (f ∘ names),fun _ => f r⟩ (f o) :=
    (force_at_sat_l χ (image_env_l f ρ) v (.bound 0) (.bound 1) (.bound 0) (.bound 2)).trans
      (forces_env_l ZN.1 χ cl _ _ ey _)
  exact left.symm.trans ((formula_image_l f onto mem ψ ρ).trans right)

include Z ZN onto mem in
theorem gh_steel_checked_top_iso {n : Nat} (χ : Formula 1 (n+11)) (cl : χ.FreeClosed)
    (P R o r : M.Domain) (params : Fin (n+10) → M.Domain) :
    GhSteelCheckedTop χ P R o r params ↔ GhSteelCheckedTop χ (f P) (f R) (f o) (f r) (f ∘ params) := by
  have namesIso u : (∀ i, Check_d M o (params i) (u i)) ↔
      (∀ i, Check_d N (f o) ((f ∘ params) i) ((f ∘ u) i)) :=
    forall_congr' fun _ => gh_steel_check_iso Z ZN f onto mem
  constructor
  · rintro ⟨u,cn,h⟩
    exact ⟨f ∘ u,(namesIso u).mp cn,(gh_steel_force_checked_iso Z ZN f onto mem χ cl P R o r u).mp h⟩
  · rintro ⟨v,cn,h⟩
    obtain ⟨u,hu⟩ := Classical.axiomOfChoice (fun i => onto (v i))
    have eq : f ∘ u = v := funext hu
    subst v
    exact ⟨u,(namesIso u).mpr cn,(gh_steel_force_checked_iso Z ZN f onto mem χ cl P R o r u).mpr h⟩

end Iso


section Small
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 5200000 in
theorem gh_steel_checked_top_small {n : Nat} {w η P R W o κ Q T b r : M.Domain}
    (host : Nat → M.Domain) (onto : Function.Surjective host)
    (hw : M.IsOmega w) (fa : M.IsSetFunctionFromTo I η w W)
    (empty : ∀ x, ¬ M.mem x o) (row : Entry_d M o κ η)
    (card : M.IsUncountableCardinal I w κ) (size : M.CardinalLessOrEqual I Q κ)
    (prod : Fp_product_d Z w η P R) (name : Rp_name_d Z w η P r)
    (O : Cond_order_d M Q T Q) (top : ∀ q, M.mem q Q → Entry_d M q b T)
    {G} (g : Generic_d M Q T Q G) (hb : G b) :
    let E := extension_l M Z Q T Q G
    let ZE := preserves_zf_l O Z g
    ∀ (i : M.Domain → E.Domain) (_checks : ∀ x, Gval_d M Q T Q G x (i x))
      {r'} (_name' : Rp_name_d ZE (i w) (i η) (i P) r')
      (χ : Formula 1 (n+11)) (_cl : χ.FreeClosed) (params : Fin (n+10) → M.Domain),
      GhSteelCheckedTop χ P R o r params ↔ GhSteelCheckedTop χ (i P) (i R) (i o) r' (i ∘ params) := by
  intro E ZE i checks r' name' χ cl params
  obtain ⟨j,jc,ifull,inj⟩ := check_map_l O Z g hb
  have ij : j = i := funext fun a => (gval_check_map_l O Z g hb j jc a (i a)).mp (checks a)
  subst j
  obtain ⟨e,ee,ew⟩ := hw.1.1
  have ho : M.mem o w := (Z.1.eq_of_same_members e o fun x => iff_of_false (ee x) (empty x)) ▸ ew
  obtain ⟨one,succ,hn⟩ := hw.1.2 o ho
  have own := (prod.empty_top_l Z hw empty).1
  have ne : o ≠ P := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ own)
  obtain ⟨G₀,g₀,go⟩ := internal_generic_l (prod.order_l Z) host onto own ne
  obtain ⟨j₀,jc₀,_,_⟩ := check_map_l (prod.order_l Z) Z g₀ go
  have ck₀ a := (gval_check_map_l (prod.order_l Z) Z g₀ go j₀ jc₀ a (j₀ a)).mpr rfl
  obtain ⟨Rstar,val⟩ := name_value_l (R:=R) (z:=P) (U:=G₀) name.name
  have hw' := image_omega_kp_l i inj ifull Z (ZF.modelsKP ZE) hw
  have fa' : E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) (i η) (i w) (i W) :=
    image_function_l i inj ifull fa
  have prod' := prod.ground_image_l Z ZE i inj ifull hw hw' fa
  have empty' x (hx : E.mem x (i o)) : False := by
    obtain ⟨t,ht,_⟩ := (ifull o x).mp hx
    exact empty t ht
  obtain ⟨host',onto'⟩ := extension_countable_l Z (B:=Q) (R:=T) (z:=Q) (G:=G) host onto
  obtain ⟨K,k,ko⟩ := internal_generic_l (prod'.order_l ZE) host' onto'
    ((image_member_l i inj ifull).mpr own) (fun eq => ne (inj eq))
  obtain ⟨kY,kyc,_,_⟩ := check_map_l (prod'.order_l ZE) ZE k ko
  have ckY a := (gval_check_map_l (prod'.order_l ZE) ZE k ko kY kyc a (kY a)).mpr rfl
  obtain ⟨Ystar,val'⟩ := name_value_l (R:=i R) (z:=i P) (U:=K) name'.name
  have agreed := gh_steel_symmetric_checked_after_small C hw ho empty hn succ fa row card size O
    (g.proper b hb).1 top prod name g hb i inj ifull jc k kY ckY name' val' g₀ j₀ ck₀ val χ cl params
  exact (gh_steel_checked_top_truth Z hw fa prod name empty χ cl params g₀ j₀ ck₀ val).trans
    (agreed.trans (gh_steel_checked_top_truth ZE hw' fa' prod' name' empty' χ cl (i ∘ params)
      k kY ckY val').symm)

set_option maxHeartbeats 12000000 in
theorem gh_steel_checked_top_small_dense {n : Nat} {w η P R W o κ Q T b D r : M.Domain}
    (host : Nat → M.Domain) (onto : Function.Surjective host)
    (hw : M.IsOmega w) (fa : M.IsSetFunctionFromTo I η w W)
    (empty : ∀ x, ¬ M.mem x o) (row : Entry_d M o κ η)
    (card : M.IsUncountableCardinal I w κ) (size : M.CardinalLessOrEqual I D κ)
    (prod : Fp_product_d Z w η P R) (name : Rp_name_d Z w η P r)
    (O : Cond_order_d M Q T Q) (top : ∀ q, M.mem q Q → Entry_d M q b T)
    (dense : Dense_set_d M Q T Q D)
    {G} (g : Generic_d M Q T Q G) (hb : G b) :
    let E := extension_l M Z Q T Q G
    let ZE := preserves_zf_l O Z g
    ∀ (i : M.Domain → E.Domain) (_checks : ∀ x, Gval_d M Q T Q G x (i x))
      {r'} (_name' : Rp_name_d ZE (i w) (i η) (i P) r')
      (χ : Formula 1 (n+11)) (_cl : χ.FreeClosed) (params : Fin (n+10) → M.Domain),
      GhSteelCheckedTop χ P R o r params ↔ GhSteelCheckedTop χ (i P) (i R) (i o) r' (i ∘ params) := by
  intro E ZE i checks r' name' χ cl params
  obtainₛ Q₀, mem := ⟪D ∪ {b}⟫
  have inf : M.IsInfiniteCardinal I w κ :=
    ⟨card.1,ZF.exists_inclusionInjection Z I (card.1.1.transitive w card.2)⟩
  have sz := ZF.infinite_insert_l I Z hw inf size mem
  have sub {x} (hx : M.mem x Q₀) : M.mem x Q :=
    ((mem x).mp hx).elim (fun h => (dense.1 x h).1) (fun e => e.symm ▸ (g.proper b hb).1)
  have nz {x X} (hx : M.mem x X) : x ≠ X := fun e => KP.mem_irrefl_d (ZF.modelsKP Z) X (e ▸ hx)
  let ψ := rd_entry0_m (.bound 1 : Term 3) .newest (.bound 2)
  let φ : BinarySchema 1 := ⟨Definitional.ClosedFormula.of_open ψ
    (h:=rd_entry0_m_freeClosed _ _ _ rfl rfl rfl)⟩
  let ρ : Env M 1 := ⟨fun _ => T,fun _ => T⟩
  obtain ⟨T₀,_,read₀⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ Q₀
  have read x y : Entry_d M x y T₀ ↔ M.mem x Q₀ ∧ M.mem y Q₀ ∧ Entry_d M x y T := by
    change M.PairMember I x y T₀ ↔ _
    exact (read₀ x y).trans (and_congr_right fun _ => and_congr_right fun _ =>
      (BinarySchema.read_open ψ _ ρ x y).trans
        (rd_entry0_sat_l Z.1 ((ρ.push x).push y) (.bound 1) .newest (.bound 2)))
  have O₀ : Cond_order_d M Q₀ T₀ Q₀ :=
    ⟨fun x hx => (read x x).mpr ⟨hx,hx,O.refl x (sub hx)⟩,
      fun x y z hx hy hz xy yz => (read x z).mpr ⟨hx,hz,
        O.trans x y z (sub hx) (sub hy) (sub hz) ((read x y).mp xy).2.2 ((read y z).mp yz).2.2⟩,
      fun x _ xx => (nz ((read x Q₀).mp xx).2.1 rfl).elim⟩
  obtain ⟨F,_,id⟩ := aut_id_l Z Q₀ T₀ Q₀
  have b₀ := (mem b).mpr (Or.inr rfl)
  have top₀ x (hx : M.mem x Q₀) := (read x b).mpr ⟨hx,b₀,top x (sub hx)⟩
  have map : Dmap_d Q₀ T₀ Q₀ Q T Q F := by
    refine dmap_of_order_l O (fun x hx _ => ⟨x,(id x x).mpr ⟨hx,rfl⟩⟩) ?_ ?_ ?_ ?_
    · intro x y xy
      obtain ⟨hx,rfl⟩ := (id x y).mp xy
      exact ⟨⟨hx,nz hx⟩,sub hx,nz (sub hx)⟩
    · exact fun x y v xy xv => ((id x y).mp xy).2.trans ((id x v).mp xv).2.symm
    · intro x y u v xu yv
      obtain ⟨hx,_eu⟩ := (id x u).mp xu
      obtain ⟨hy,_ev⟩ := (id y v).mp yv
      subst u v
      exact ⟨fun h => (read x y).mpr ⟨hx,hy,h⟩,fun h => ((read x y).mp h).2.2⟩
    · intro x hx hne
      obtain ⟨y,yx,hy⟩ := dense.2 x hx hne
      exact ⟨y,y,(id y y).mpr ⟨(mem y).mpr (Or.inl hy),rfl⟩,yx.2.2⟩
  let G₀ := Pull_generic_d M F G
  have gb : G₀ b := ⟨b,(id b b).mpr ⟨b₀,rfl⟩,hb⟩
  have g₀ : Generic_d M Q₀ T₀ Q₀ G₀ :=
    reg_generic_l O₀ O Z (map.regular_l O) g ⟨b,gb⟩
  let U := extension_l M Z Q₀ T₀ Q₀ G₀
  let ZU := preserves_zf_l O₀ Z g₀
  obtain ⟨j,jc,_,_⟩ := check_map_l O₀ Z g₀ gb
  have jg x := (gval_check_map_l O₀ Z g₀ gb j jc x (j x)).mpr rfl
  obtain ⟨f,fm,_,fo,fg⟩ := map.ground_l Z O₀ O g
  have fix x : f (j x) = i x := ((fg x (j x)).mp (jg x)).unique_l O Z g (checks x)
  obtain ⟨s,fs⟩ := fo r'
  have nat : Rp_name_d ZU (j w) (j η) (j P) s := by
    have he : Rp_name_d ZE (f (j w)) (f (j η)) (f (j P)) (f s) := by rwa [fix,fix,fix,fs]
    transferₛ from he via f
  have old := gh_steel_checked_top_small C host onto hw fa empty row card sz prod name O₀ top₀
    g₀ gb j jg nat χ cl params
  have moved := gh_steel_checked_top_iso ZU ZE f fo fm χ cl (j P) (j R) (j o) s (j ∘ params)
  rw [fix,fix,fix,fs,show f ∘ (j ∘ params) = i ∘ params from funext fun t => fix (params t)] at moved
  exact old.trans moved


set_option maxHeartbeats 6200000 in
/-- The generic clause for literal closed symmetric queries along the
actual native signed-tree shell.  All parameters in the lower model,
including new reals in it, pass to the given upper tower extension. -/
theorem gh_steel_checked_top_shell {N : Structure.{u}} (ZN : N.Models ZF)
    {n : Nat} {w η P R W o κ r : M.Domain} (e : CheckedMap M N)
    (factor : NativeShellFactor Z κ e)
    (host : Nat → M.Domain) (onto : Function.Surjective host)
    (hw : M.IsOmega w) (fa : M.IsSetFunctionFromTo I η w W)
    (empty : ∀ x, ¬ M.mem x o) (row : Entry_d M o κ η)
    (card : M.IsUncountableCardinal I w κ)
    (prod : Fp_product_d Z w η P R) (name : Rp_name_d Z w η P r)
    {r'} (name' : Rp_name_d ZN (e.map w) (e.map η) (e.map P) r')
    (χ : Formula 1 (n+11)) (cl : χ.FreeClosed) (params : Fin (n+10) → M.Domain) :
    GhSteelCheckedTop χ P R o r params ↔
      GhSteelCheckedTop χ (e.map P) (e.map R) (e.map o) r' (e.map ∘ params) := by
  let Y := extension_l M Z factor.D factor.U factor.D factor.J
  let ZY := preserves_zf_l factor.order Z factor.generic
  obtain ⟨j,jc,jf,ji⟩ := check_map_l factor.order Z factor.generic factor.accepted
  have jg x := (gval_check_map_l factor.order Z factor.generic factor.accepted j jc x (j x)).mpr rfl
  obtain ⟨f,fm,_,fo,fg⟩ := factor.iso
  have fix a : f (j a) = e.map a := ((fg a (j a)).mp (jg a)).symm
  obtain ⟨r₀,fr⟩ := fo r'
  have fresh : Rp_name_d ZY (j w) (j η) (j P) r₀ := by
    have he : Rp_name_d ZN (f (j w)) (f (j η)) (f (j P)) (f r₀) := by rwa [fix,fix,fix,fr]
    transferₛ from he via f
  have old := gh_steel_checked_top_small_dense C host onto hw fa empty row card factor.size prod name
    factor.order factor.top factor.dense factor.generic factor.accepted j jg fresh χ cl params
  have moved := gh_steel_checked_top_iso ZY ZN f fo fm χ cl (j P) (j R) (j o) r₀ (j ∘ params)
  rw [fix,fix,fix,fr,show f ∘ (j ∘ params) = e.map ∘ params from funext fun t => fix (params t)] at moved
  exact old.trans moved

end Small
#print axioms gh_steel_checked_top_small_dense
#print axioms gh_steel_checked_top_shell

#print axioms gh_steel_checked_top_truth
#print axioms gh_steel_checked_top_iso
end UltimateL.Intro.RankMarker

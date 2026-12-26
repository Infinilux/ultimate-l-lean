import UBDerivedBirthTailFactor
import UBDerivedSmallGenericUnionHit
import UBDerivedProbeUnionOldBranch
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W X M N:Structure.{0}} (CW:W.Models ZFC)(ZX:X.Models ZF)(ZM:M.Models ZF)(ZN:N.Models ZF)
local_alias "Z"=>ZFC.models_zf_l CW
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
local_alias "J"=>kp_pair_l (ZF.modelsKP ZN)
variable {w lam Kp P R:W.Domain} {f:X.Domain}
variable (j:FullMap W X)
local notation "G"=> (fun p=>X.mem (j.map p) f)
local_alias "E"=>extension_l W Z P R P (fun p=>X.mem (j.map p) f)
variable (e:FullMap W E)
local notation "Stage"=>OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 9000000

include CW ZX ZM ZN in
theorem vp_birth_union_old_branch (count:∃d:Nat→W.Domain,Function.Surjective d)
    (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (cof:∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧W.mem w κ∧
      W.IsRegularCardinal I κ∧W.IsStrongLimitCardinal I κ)
    (high:Levy Z w lam Kp P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    (m:FullMap M N)(k:FullMap N X)(i:FullMap W N)(wk:∀a,k.map (i.map a)=j.map a)
    {ω Rm:M.Domain}(real:Baire_d (kp_pair_l (ZF.modelsKP ZM)) ω Rm)
    (bounded:∀x,X.mem x (k.map (m.map Rm))↔VpNativeBoundedReal Z j w lam f x)
    (s:Stage)(u:FullMap s.model N)(ur:∀a,u.map (s.j.map a)=i.map a)
    (_us:∀D y,s.model.MemberSubset y (s.j.map D)→k.map (u.map y)=r.map (s.i.map y))
    (cofS:∀α,s.model.mem α (s.j.map lam)→∃κ,s.model.mem κ (s.j.map lam)∧s.model.mem α κ∧s.model.mem (s.j.map w) κ∧
      s.model.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) κ∧
      s.model.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) κ)
    {B Rw H D X0 G0 A Γ Y F d HT HS Tp Tn:s.model.Domain}
    (tab:s.model.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) H (s.j.map lam) D)
    (read:∀α p,Rd_entry_d α p H→VpBoundedProbe s.zfc (s.j.map w) Rw B (s.j.map lam) α p)
    (data:VpProbeUnionData s.zfc (s.j.map w) Rw B (s.j.map lam) H X0 G0 A Γ Y F d HT HS Tp Tn)
    {Y₀ F₀:W.Domain}(ye:s.j.map Y₀=Y)(fe:s.j.map F₀=F)
    {x:M.Domain}(xr:M.mem x Rm):
    ∃b,M.mem x Rm∧HCActual (M:=M) ω b∧HCActual (M:=N) (u.map (s.j.map w)) (m.map b)∧
      N.IsSetFunctionFromTo J (m.map b) (u.map (s.j.map w)) (u.map Y)∧
      (Branch_d (u.map F) (u.map Tp) (m.map b)∨Branch_d (u.map F) (u.map Tn) (m.map b))∧
      N.IsLeftFunctionProjection J (m.map x) (m.map b) (u.map (s.j.map w)) (u.map (s.j.map w)):=by
  let a:=m.composed k
  let ZS:=ZFC.models_zf_l s.zfc
  let KS:=ZF.modelsKP ZS
  let ZE:=preserves_zf_l (Levy.poset Z high) Z gen
  have wN:=image_omega_kp_l i.map i.inj i.full Z (ZF.modelsKP ZN) hw
  have mw:=image_omega_kp_l m.map m.inj m.full ZM (ZF.modelsKP ZN) real.1
  have we : i.map w=m.map ω:=wN.eq_l ZN.1 mw
  have xR:X.mem (a.map x) (a.map Rm):=a.mem.mpr xr
  have xf:=fn0_of_function_l (ZF.modelsKP ZM) ((real.2 x).mp xr)
  have xX:Fn0_d (j.map w) (j.map w) (a.map x):=by
    have eq:j.map w=a.map ω:=(wk w).symm.trans (congrArg k.map we)
    exact eq.symm ▸ image_fn0_weak_l (ZF.modelsKP ZM) ZX.1 a.map a.inj a.full xf
  obtain ⟨t₀,y₀,yx₀,yf₀⟩:=vp_native_bound_stage_of_real CW ZX j e hw ol high gen eg r rg xX ((bounded _).mp xR)
  obtain ⟨t,st,h,hn,y,yf,yt⟩:=vp_native_move_real_after CW j e ZE hw ol s t₀ yf₀
  have yx : r.map (t.i.map y)=a.map x:=(congrArg r.map yt).trans yx₀
  obtain ⟨Q,L,O,small,Hg,gg,v,vg,q,qo,align⟩:=vp_birth_later_small_tail CW e hw ol cof s t st
  let ZV:=preserves_zf_l O ZS gg
  let KV:=ZF.modelsKP ZV
  let ZT:=ZFC.models_zf_l t.zfc
  let KT:=ZF.modelsKP ZT
  obtain ⟨y',y'e⟩:=qo y
  have y'r:Fn0_d (v.map (s.j.map w)) (v.map (s.j.map w)) y' := by
    apply (rq_fn_image_l ZV ZT q.map q.inj q.full _ _ _).mpr
    rw [align,y'e]; exact yf
  obtain ⟨s₀,sonto⟩:=count
  have countS:∃n:Nat→s.model.Domain,Function.Surjective n:=
    extension_countable_l Z s₀ sonto
  have wS:=image_omega_kp_l s.j.map s.j.inj s.j.full Z KS hw
  have lamS: s.model.IsOrdinal (s.j.map lam):=(KP.kp_ord_image_l K KS s.j.map s.j.inj s.j.full).mp ol
  obtain ⟨δ,δl,b,bf,bb,bx,bd⟩:=vp_fixed_probe_small_union_hit s.zfc countS wS lamS cofS tab read data O gg small v vg y'r
  obtain ⟨δ₀,d₀l,δe⟩:=(s.j.full lam δ).mp δl
  have bfT : t.model.IsSetFunctionFromTo (kp_pair_l KT) (q.map b) (t.j.map w) (t.j.map Y₀) := by
    rw [←align w,←align Y₀,ye]
    exact image_function_l (hEN:=ZT.1) (hPN:=KP.exists_pair KT) q.map q.inj q.full bf
  have bdT n p (np:Rd_entry_d n p (q.map b)):∃i z α β,KPair_d t.model p i z∧KPair_d t.model z α β∧
      t.model.mem i (t.j.map w)∧t.model.mem α (t.j.map δ₀)∧t.model.mem β (t.j.map δ₀):=by
    obtain ⟨n₀,p₀,np₀,ne,rfl⟩:=image_entry_pull_l KV ZT.1 q.map q.inj q.full np
    obtain ⟨i,z,α,β,pai,pab,iw,aδ,bδ⟩:=bd n₀ p₀ np₀
    exact ⟨q.map i,q.map z,q.map α,q.map β,image_kpair_l q.map q.full pai,image_kpair_l q.map q.full pab,
      align w ▸ q.mem.mpr iw, (show q.map (v.map δ)=t.j.map δ₀ from δe ▸ align δ₀) ▸ q.mem.mpr aδ,
      (show q.map (v.map δ)=t.j.map δ₀ from δe ▸ align δ₀) ▸ q.mem.mpr bδ⟩
  obtain ⟨b₀,bhc,be⟩:=vp_bounded_tag_function_capture CW ZX ZM j e hw ol cof high gen eg r rg a real bounded t d₀l bfT bdT
  let hT := q.composed (t.i.composed r)
  let vX := v.composed hT
  let uX := u.composed k
  have vAlign c : vX.map (s.j.map c)=j.map c := by
    change r.map (t.i.map (q.map (v.map (s.j.map c))))=j.map c
    rw [align,t.square];exact rg _ _ (eg _)
  have uAlign c : uX.map (s.j.map c)=j.map c := (congrArg k.map (ur c)).trans (wk c)
  have same (C T:s.model.Domain) (C₀:W.Domain)(ce:s.j.map C₀=C)(sub:s.model.MemberSubset T C):
      vX.map T=uX.map T := by
    apply vp_ground_subset_unique ZX j s.j vX uX vAlign uAlign
    have sub':s.model.MemberSubset T (s.j.map C₀):=ce.symm ▸ sub
    exact vAlign C₀ ▸ (image_subset_iff_l vX.map vX.inj vX.full).mpr sub'
  have ysame : vX.map Y=uX.map Y := ye ▸ (vAlign Y₀).trans (uAlign Y₀).symm
  have fsame : vX.map F=uX.map F := fe ▸ (vAlign F₀).trans (uAlign F₀).symm
  have wsame : vX.map (s.j.map w)=uX.map (s.j.map w):=(vAlign w).trans (uAlign w).symm
  have brEq : hT.map b=k.map (m.map b₀):=be.symm
  have ff : Fn0_d (uX.map (s.j.map w)) (uX.map Y) (k.map (m.map b₀)) := by
    have hx:=image_fn0_weak_l KV ZX.1 hT.map hT.inj hT.full (fn0_of_function_l KV bf)
    change Fn0_d (vX.map (s.j.map w)) (vX.map Y) (hT.map b) at hx
    rw [wsame,ysame,brEq] at hx
    exact hx
  have ffN:=fn0_function_l (ZF.modelsKP ZN) ((rq_fn_image_l ZN ZX k.map k.inj k.full _ _ _).mpr ff)
  have branch (T:s.model.Domain)(tree:Tree_d F T)(br:Branch_d (v.map F) (v.map T) b):
      Branch_d (u.map F) (u.map T) (m.map b₀) := by
    apply (vp_literal_branch_image k).mpr
    have hx:=(vp_literal_branch_image hT).mp br
    change Branch_d (vX.map F) (vX.map T) (hT.map b) at hx
    rw [fsame,same F T F₀ fe tree.1,brEq] at hx
    exact hx
  have left : N.IsLeftFunctionProjection J (m.map x) (m.map b₀) (u.map (s.j.map w)) (u.map (s.j.map w)) := by
    apply (vp_literal_left_projection_image ZN ZX k).mpr
    have hx:=(vp_literal_left_projection_image ZV ZX hT).mp bx
    change X.IsLeftFunctionProjection (kp_pair_l (ZF.modelsKP ZX)) (hT.map y') (hT.map b) (vX.map (s.j.map w)) (vX.map (s.j.map w)) at hx
    have hy:hT.map y'=k.map (m.map x):=(congrArg (fun z=>r.map (t.i.map z)) y'e).trans yx
    rw [hy,brEq,wsame] at hx
    exact hx
  exact ⟨b₀,xr,bhc,((ur w).trans we).symm ▸ hc_actual_image ZM ZN m bhc,ffN,
    bb.elim (fun h=>.inl (branch Tp data.posTree h)) (fun h=>.inr (branch Tn data.negTree h)),left⟩

#print axioms vp_birth_union_old_branch
end UltimateL.HODSeat.RelativeDegree.Vopenka

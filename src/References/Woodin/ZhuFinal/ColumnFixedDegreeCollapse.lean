import ColumnFixedDegreeFilter
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem fixed_degree_extensional {D U V X p o Q C T : M.Domain}
    (ultra : Maximal_d (ℳ:=M) D U)
    (space : M.IsFunctionSpace J X D V) (tr : M.TransitiveSet V) (ov : M.mem o V)
    (od : ∀ y,M.mem y V→Ob_d p y)
    (quo : PositiveFactorQuotient Z (factorId M) X U Q C T) :
    Wc_ext_d C T := by
  intro a ac b bc same
  obtain ⟨f,fx,fa⟩ := quo.onto a ac
  obtain ⟨g,gx,gb⟩ := quo.onto b bc
  have ff := (space f).mp fx
  have gf := (space g).mp gx
  change Rd_entry_d f a Q at fa
  change Rd_entry_d g b Q at gb
  apply Classical.byContradiction
  intro ne
  obtainₛ X₀,xr := ⟪x∈D | ∃u,rd_entry0_sat_l(x,u,f)∧rd_entry0_sat_l(x,u,g)⟫
  obtain ⟨p₀,pu,ph⟩ := (large_filter_not Z ultra ⟨X₀,xr⟩).mpr (fun yes=>ne ((quo.eq_read f g a b fa gb).mpr yes))
  obtain ⟨h,hX,discord⟩ := fixed_discord_section Z space tr ov od fx gx
  have hf := (space h).mp hX
  obtain ⟨c,cC,hc⟩ := quo.proj.2.2 h hX
  change Rd_entry_d h c Q at hc
  obtainₛ X₁,sr := ⟪x∈D | ∃y z,rd_entry0_sat_l(x,y,h)∧rd_entry0_sat_l(x,z,f)∧y∈z⟫
  have loc x (xp : M.mem x p₀) : ∃ y u v,Rd_entry_d x y h ∧ Rd_entry_d x u f ∧ Rd_entry_d x v g ∧
      ((M.mem y u ∧ ¬M.mem y v)∨(M.mem y v∧¬M.mem y u)) := by
    have xd := ultra.1.1 p₀ pu x xp
    obtain ⟨u,uV,xu⟩ := ff.2.2 x xd
    obtain ⟨v,vV,xv⟩ := gf.2.2 x xd
    obtain ⟨y,yV,xy⟩ := hf.2.2 x xd
    have uv : u≠v := fun eq=>ph x xp ⟨u,xu,eq.symm ▸ xv⟩
    exact ⟨y,u,v,xy,xu,xv,discord x u v y xu xv xy uv⟩
  have equiv := (quo.mem_read h f c a hc fa).symm.trans ((same c cC).trans (quo.mem_read h g c b hc gb))
  by_cases left : GroundLarge (fun q=>M.mem q U) (fun x=>∃y z,Rd_entry_d x y h∧Rd_entry_d x z f∧M.mem y z)
  · have right := equiv.mp left
    obtain ⟨q,qu,qhit⟩ := left
    obtain ⟨r,ru,rhit⟩ := right
    obtain ⟨s,su,sp,sq⟩ := ultra.1.2.2.2 p₀ q pu qu
    obtain ⟨t,tu,ts,tr⟩ := ultra.1.2.2.2 s r su ru
    obtain ⟨x,xt⟩ := ultra.2.1 t tu
    obtain ⟨y,u,v,xy,xu,xv,dis⟩ := loc x (sp x (ts x xt))
    obtain ⟨y',u',xy',xu',yu⟩ := qhit x (sq x (ts x xt))
    obtain ⟨y'',v',xy'',xv',yv⟩ := rhit x (tr x xt)
    have yU := hf.1.2 x y' y xy' xy ▸ ff.1.2 x u' u xu' xu ▸ yu
    have yV := hf.1.2 x y'' y xy'' xy ▸ gf.1.2 x v' v xv' xv ▸ yv
    exact dis.elim (fun h=>h.2 yV) (fun h=>h.2 yU)
  · obtain ⟨q,qu,qn⟩ := (large_filter_not Z ultra ⟨X₁,sr⟩).mpr left
    obtain ⟨s,su,sp,sq⟩ := ultra.1.2.2.2 p₀ q pu qu
    have right : GroundLarge (fun q=>M.mem q U) (fun x=>∃y z,Rd_entry_d x y h∧Rd_entry_d x z g∧M.mem y z) := by
      refine ⟨s,su,fun x xs=>?_⟩
      obtain ⟨y,u,v,xy,xu,xv,dis⟩ := loc x (sp x xs)
      have no : ¬ M.mem y u := fun yes=> qn x (sq x xs) ⟨y,u,xy,xu,yes⟩
      exact ⟨y,v,xy,xv,(dis.resolve_left (fun h=>no h.1)).1⟩
    exact left (equiv.mpr right)

theorem fixed_degree_collapse {w D U V X p o : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ:=M) D U) (cc : Cc_d w D U)
    (space : M.IsFunctionSpace J X D V) (tr : M.TransitiveSet V) (ov : M.mem o V)
    (od : ∀y,M.mem y V→Ob_d p y) :
    ∃ Q h B,FactorCollapseRead (factorId M) X U Q h B := by
  obtain ⟨Q,C,T,quo,wf⟩ := fixed_degree_quotient Z hw dc ultra cc space ⟨o,ov⟩
  obtain ⟨B,h,collapse⟩ := wc_map_exists_l Z wf
  have ext := fixed_degree_extensional Z ultra space tr ov od quo
  exact ⟨Q,h,B,factor_collapse_read Z (factorId M) quo (collapse.iso_l Z ext)⟩

#print axioms fixed_degree_collapse
end UltimateL.RouteCol

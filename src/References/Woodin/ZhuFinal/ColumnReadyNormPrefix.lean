import UltimateL_WoodinGHReadySignedTable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1600000

set_predicate VpNormPrefix / vp_norm_prefix_m (R C a H) in M using Z.1 satisfies vp_norm_prefix_read :=
  ⟪ (∀ p∈H, ∃x∈R,∃i∈a,kpair0_sat_l(p,x,i)) ∧
    (∀ i∈a, ∃x∈R,rd_entry0_sat_l(x,i,H)) ∧
    (∀ x∈R,∀ y∈R,∀ i∈a,∀ j∈a,rd_entry0_sat_l(x,i,H) → rd_entry0_sat_l(y,j,H) →
       (rd_entry0_sat_l(x,y,C) ↔ i∈j)) ∧
    (∀ x∈R,∀ y∈R,∀ j∈a,rd_entry0_sat_l(y,j,H)→ ¬rd_entry0_sat_l(y,x,C) →
       ∃i∈a,rd_entry0_sat_l(x,i,H)) ⟫

theorem vp_prefix_exact {R C α f a H : M.Domain}
    (oa : M.IsOrdinal α) (sub : M.MemberSubset a α)
    (isao : M.IsOrdinal a) (fn : M.IsSetFunctionFromTo I f R α)
    (onto : M.IsSetSurjectiveOnto I f R α)
    (compare : ∀ x y i j,Rd_entry_d x i f→ Rd_entry_d y j f→ (Rd_entry_d x y C ↔ M.mem i j))
    (pref : VpNormPrefix R C a H) :
    ∀ x i,Rd_entry_d x i H ↔ Rd_entry_d x i f ∧ M.mem i a := by
  have p := pref
  obtain ⟨typed,cover,cmp,down⟩ := p
  have bounds {x i} (h : Rd_entry_d x i H) : M.mem x R ∧ M.mem i a := by
    obtain ⟨t,tx,th⟩ := h
    obtain ⟨y,yr,j,ja,ty⟩ := typed t th
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tx ty
    exact ⟨yr,ja⟩
  have agree : ∀ x i,Rd_entry_d x i H→ Rd_entry_d x i f := by
    intro x i h
    apply Classical.byContradiction
    intro no
    obtainₛ D,law := ⟪j∈a | ∃y∈R,rd_entry0_sat_l(y,j,H) ∧ ¬ rd_entry0_sat_l(y,j,f)⟫
    obtain ⟨j,jD,least⟩ := KP.mem_minimal_exists_d K ⟨i,(law i).mpr ⟨(bounds h).2,x,(bounds h).1,h,no⟩⟩
    obtain ⟨ja,y,yr,yj,ny⟩ := (law j).mp jD
    obtain ⟨b,bα,yb⟩ := fn.2.2 y yr
    have smaller t z (tj : M.mem t j) (tr : M.mem t a) (zr : M.mem z R) (zt : Rd_entry_d z t H) : Rd_entry_d z t f := by
      apply Classical.byContradiction
      intro n
      exact least t ((law t).mpr ⟨tr,z,zr,zt,n⟩) tj
    rcases KP.ordinal_trichotomy_l K (oa.mem (sub j ja)) (oa.mem bα) with eq|jb|bj
    · exact ny (eq.symm ▸ yb)
    · obtain ⟨z,zr,zj⟩ := onto j (sub j ja)
      have zy := (compare z y j b zj yb).mpr jb
      have nyz : ¬Rd_entry_d y z C := fun q => KP.mem_irrefl_d K b ((oa.mem bα).transitive j jb b ((compare y z b j yb zj).mp q))
      obtain ⟨t,ta,zt⟩ := down z zr y yr j ja yj nyz
      have tj := (cmp z zr y yr t ta j ja zt yj).mp zy
      have zt' := smaller t z tj ta zr zt
      have eq := fn.1.2 _ _ _ zt' zj
      exact KP.mem_irrefl_d K j (eq ▸ tj)
    · have ba := isao.transitive j ja b bj
      obtain ⟨z,zr,zb⟩ := cover b ba
      have zb' := smaller b z bj ba zr zb
      have zy := (cmp z zr y yr b ba j ja zb yj).mpr bj
      exact KP.mem_irrefl_d K b ((compare z y b b zb' yb).mp zy)
  intro x i
  constructor
  · intro h
    exact ⟨agree x i h,(bounds h).2⟩
  · rintro ⟨xf,ia⟩
    obtain ⟨y,yr,yi⟩ := cover i ia
    have yf := agree y i yi
    have xr := fn.input_mem_of_pairMember xf
    have nyx : ¬Rd_entry_d y x C := fun r => KP.mem_irrefl_d K i ((compare y x i i yf xf).mp r)
    obtain ⟨j,_ja,xj⟩ := down x xr y yr i ia yi nyx
    have eq := fn.1.2 _ _ _ (agree x j xj) xf
    exact eq ▸ xj

#print axioms vp_prefix_exact
end UltimateL.RouteCol

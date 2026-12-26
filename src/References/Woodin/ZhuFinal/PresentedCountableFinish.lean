import PresentedCountableCompare
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000

theorem sum_comparison_pc {w R θ κ S N z B E G:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (sf:M.IsSetFunctionFromTo J S w κ) (ns:CountableNorms Z w R θ S N)
    (sum:NormSum Z w κ S B E) (zw:M.mem z w)
    (gf:M.IsSetFunctionFromTo J G R B)
    (gr:∀ p b,Rd_entry_d p b G↔M.mem p R∧SumNormValue Z w z S N p b)
    {l r:M.Domain→M.Domain} (co:GhCoordinates (M:=M) w l r)
    (spl:∀ t,Fn0_d w w t→GhSplit Z w t (l t) (r t)) :
    GhPointclass Z w R θ (fun t=>∃ u v,Rd_entry_d (l t) u G∧Rd_entry_d (r t) v G∧Rd_entry_d u v E) := by
  obtain ⟨d,digit⟩:=gh_digit_read (M:=M) zw
  have top:=gh_pc_unconditional_top Z real ad dc th
  have cross:=gh_pc_less Z real ad dc th zw top digit
    (gh_real_comp Z real co.1 co.1) (gh_real_comp Z real co.1 co.2.1)
  have same:=same_index_union Z real ad dc th sf ns zw co spl
  apply gh_pc_congr Z (gh_pc_or Z real ad dc th cross same)
  intro t tf
  have pf:=co.1.2.2 t tf
  have qf:=co.2.1.2.2 t tf
  have lf:=co.1.2.2 _ pf
  have rf:=co.1.2.2 _ qf
  obtain ⟨u,ub,pu⟩:=gf.2.2 _ ((real.2 _).mpr (fn0_function_l K pf))
  obtain ⟨v,vb,qv⟩:=gf.2.2 _ ((real.2 _).mpr (fn0_function_l K qf))
  obtain ⟨_,p₀,p₁,i,a,ps,zi,pa,ua⟩:=(gr _ _).mp pu
  obtain ⟨_,q₀,q₁,j,b,qs,zj,qb,vb'⟩:=(gr _ _).mp qv
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 (spl _ pf) ps
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 (spl _ qf) qs
  have iw:=(lf.bound_l zi).2
  have jw:=(rf.bound_l zj).2
  have di:=gh_digit_eq Z digit lf zi
  have dj:=gh_digit_eq Z digit rf zj
  obtain ⟨η,F,Y,row⟩:=indexed_norm_row Z sf ns iw
  obtain ⟨ξ,L,H,row'⟩:=indexed_norm_row Z sf ns jw
  have ar:=(indexed_value_read Z sf ns row).mp pa
  have br:=(indexed_value_read Z sf ns row').mp qb
  have edge:=sum.compare u v i j a b η ξ iw jw row.index row'.index
    (row.fn.output_mem_of_pairMember ar) (row'.fn.output_mem_of_pairMember br) ua vb'
  have sRead:(∃ k,M.mem k w∧SameIndexComparison Z w z S N k t)↔(i=j∧M.mem a b):=by
    constructor
    · rintro ⟨k,kw,p,q,x,y,h,g,c,e,hs,hp,hq,zk,zl,pc,qe,ce⟩
      obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 (spl t tf) hs
      obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 (spl _ pf) hp
      obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 (spl _ qf) hq
      obtain rfl:=(fn0_function_l K lf).1.2 z i k zi zk
      have eq:=(fn0_function_l K rf).1.2 z j i zj zl
      have cEq:=row.fn.1.2 _ _ _ ar ((indexed_value_read Z sf ns row).mp pc)
      subst c
      have eEq:=row'.fn.1.2 _ _ _ br ((indexed_value_read Z sf ns row').mp (eq ▸ qe))
      exact ⟨eq.symm,eEq ▸ ce⟩
    · rintro ⟨rfl,ab⟩
      exact ⟨i,iw,l t,r t,l (l t),l (r t),r (l t),r (r t),a,b,
        spl t tf,spl _ pf,spl _ qf,zi,zj,pa,qb,ab⟩
  simp only [Function.comp_apply]
  rw [di,dj,sRead,←edge]
  exact ⟨fun h=>⟨u,v,pu,qv,h⟩,fun ⟨u',v',h,k,e⟩=>
    gf.1.2 _ _ _ h pu ▸ gf.1.2 _ _ _ k qv ▸ e⟩

theorem countable_sum_norm {w R θ κ S:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (ord:M.IsOrdinal κ) (sf:M.IsSetFunctionFromTo J S w κ)
    (each:∀ i η,Rd_entry_d i η S→GhPresentedNorm Z w R θ η):
    ∃ h B E H, M.IsOrdinal h∧M.mem h θ∧GhPresentedNorm Z w R θ h∧
      NormSum Z w κ S B E∧OrderRank Z B E h H := by
  obtain ⟨N,ns⟩:=countable_norm_select Z real dc sf each
  obtain ⟨B,E,su⟩:=norm_sum_order Z real.1 ord sf
  obtain ⟨h,typ,_⟩:=ZF.wellOrderType_existsUnique Z J su.well
  obtain ⟨H,hr⟩:=collapse_order_rank Z su.well typ
  obtain ⟨z,_,zw⟩:=real.1.1.1
  obtain ⟨G,gf,go,gr⟩:=sum_value_map Z real sf ns su zw
  obtainₛ F,ff,fr:=⟪H ∘ G⟫ via gf,hr.bij.1.1
  have fo:M.IsSetSurjectiveOnto J F R h:=by
    intro a ah
    obtain ⟨u,ub,ua⟩:=hr.bij.2 a ah
    obtain ⟨x,xr,xu⟩:=go u ub
    exact ⟨x,xr,(fr x a).mpr ⟨xr,u,xu,ua⟩⟩
  obtain ⟨l,r,co,spl⟩:=gh_coordinates_split Z real
  obtain ⟨Y,yp,yr⟩:=sum_comparison_pc Z real ad dc th sf ns su zw gf gr co spl
  refine ⟨h,B,E,H,hr.ordinal,surjected_ordinal_below_theta Z th hr.ordinal ff fo,
    ⟨F,Y,ff,fo,yp,?_⟩,su,hr⟩
  intro t tr x xr y yr' sp
  have tf:=fn0_of_function_l K ((real.2 t).mp tr)
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 (spl t tf) sp
  apply (yr t tf).trans
  constructor
  · rintro ⟨u,v,xu,yv,uv⟩
    obtain ⟨a,ah,ua⟩:=hr.bij.1.1.2.2 _ (gf.output_mem_of_pairMember xu)
    obtain ⟨b,bh,vb⟩:=hr.bij.1.1.2.2 _ (gf.output_mem_of_pairMember yv)
    exact ⟨a,ah,(fr _ _).mpr ⟨xr,u,xu,ua⟩,b,bh,(fr _ _).mpr ⟨yr',v,yv,vb⟩,
      (hr.read u v a b ua vb).mp uv⟩
  · rintro ⟨a,_,xa,b,_,yb,ab⟩
    obtain ⟨_,u,xu,ua⟩:=(fr _ _).mp xa
    obtain ⟨_,v,yv,vb⟩:=(fr _ _).mp yb
    exact ⟨u,v,xu,yv,(hr.read u v a b ua vb).mpr ab⟩

#print axioms sum_comparison_pc
#print axioms countable_sum_norm
end UltimateL.RouteUniform

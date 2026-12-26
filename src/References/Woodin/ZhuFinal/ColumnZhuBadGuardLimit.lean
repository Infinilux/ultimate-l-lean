import ColumnZhuBadGuardMonotone
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

structure ZhuBadPrefixPack (w n NP one full marker d e f g r s:M.Domain) where
  d0:M.Domain
  e0:M.Domain
  f0:M.Domain
  g0:M.Domain
  r0:M.Domain
  s0:M.Domain
  df:M.IsSetFunctionFromTo J d0 n w
  ef:M.IsSetFunctionFromTo J e0 n w
  ff:M.IsSetFunctionFromTo J f0 n w
  gf:M.IsSetFunctionFromTo J g0 n w
  rf:M.IsSetFunctionFromTo J r0 n w
  sf:M.IsSetFunctionFromTo J s0 n w
  ds:M.MemberSubset d0 d
  es:M.MemberSubset e0 e
  fs:M.MemberSubset f0 f
  gs:M.MemberSubset g0 g
  rs:M.MemberSubset r0 r
  ss:M.MemberSubset s0 s
  guard:ZhuBadFiniteGuard Z NP one d0 e0 full marker f0 g0 r0 s0

include Z in
theorem zhu_bad_guard_limit {w NP one full marker d e f g r s:M.Domain}
    (hw:M.IsOmega w)
    (df:M.IsSetFunctionFromTo J d w w)(ef:M.IsSetFunctionFromTo J e w w)
    (ff:M.IsSetFunctionFromTo J f w w)(gf:M.IsSetFunctionFromTo J g w w)
    (rf:M.IsSetFunctionFromTo J r w w)(sf:M.IsSetFunctionFromTo J s w w)
    (pref:∀n,M.mem n w→Nonempty (ZhuBadPrefixPack Z w n NP one full marker d e f g r s)):
    ZhuBadFiniteGuard Z NP one d e full marker f g r s:=by
  have choose (L:List M.Domain) (ty:∀i∈L,M.mem i w):∃n,(∀i∈L,M.mem i n)∧
      Nonempty (ZhuBadPrefixPack Z w n NP one full marker d e f g r s):=by
    obtain ⟨n,nw,bound⟩:=zhu_omega_list_upper Z hw L ty
    exact ⟨n,bound,pref n nw⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j k c ia ij jk kc
    obtain ⟨L,ty,active⟩:=zhu_diag_local_support Z df ia
    obtain ⟨n,bound,⟨p⟩⟩:=choose (L++[i,k]) (by
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact ty x h
      · simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
        rcases h with rfl|rfl
        · exact ff.input_mem_of_pairMember ij
        · exact ef.input_mem_of_pairMember kc)
    exact p.guard.1 i j k c
      (active n p.d0 p.df p.ds (fun x hx=>bound x (List.mem_append.mpr (.inl hx))))
      (zhu_subfunction_entry Z p.ff ff p.fs (bound i (List.mem_append.mpr (.inr (List.mem_cons_self ..)))) ij)
      jk (zhu_subfunction_entry Z p.ef ef p.es (bound k (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) kc)
  · intro i j k c ia ij jm kc ne
    obtain ⟨L,ty,active⟩:=zhu_diag_local_support Z df ia
    obtain ⟨n,bound,⟨p⟩⟩:=choose (L++[i,k]) (by
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact ty x h
      · simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
        rcases h with rfl|rfl
        · exact ff.input_mem_of_pairMember ij
        · exact ef.input_mem_of_pairMember kc)
    exact p.guard.2.1 i j k c
      (active n p.d0 p.df p.ds (fun x hx=>bound x (List.mem_append.mpr (.inl hx))))
      (zhu_subfunction_entry Z p.ff ff p.fs (bound i (List.mem_append.mpr (.inr (List.mem_cons_self ..)))) ij)
      jm (zhu_subfunction_entry Z p.ef ef p.es (bound k (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) kc) ne
  · intro i j k ia ij jk
    obtain ⟨L,ty,active⟩:=zhu_diag_local_support Z df ia
    obtain ⟨n,bound,⟨p⟩⟩:=choose (L++[i,j]) (by
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact ty x h
      · simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
        rcases h with rfl|rfl
        · exact ff.input_mem_of_pairMember ij
        · exact gf.input_mem_of_pairMember jk)
    exact p.guard.2.2.1 i j k
      (active n p.d0 p.df p.ds (fun x hx=>bound x (List.mem_append.mpr (.inl hx))))
      (zhu_subfunction_entry Z p.ff ff p.fs (bound i (List.mem_append.mpr (.inr (List.mem_cons_self ..)))) ij)
      (zhu_subfunction_entry Z p.gf gf p.gs (bound j (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) jk)
  · intro j i k c jt ji ik kc
    obtain ⟨L,ty,target⟩:=zhu_target_local_support Z ef jt
    obtain ⟨n,bound,⟨p⟩⟩:=choose (L++[j,k]) (by
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact ty x h
      · simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
        rcases h with rfl|rfl
        · exact gf.input_mem_of_pairMember ji
        · exact df.input_mem_of_pairMember kc)
    exact p.guard.2.2.2.1 j i k c
      (target n p.e0 p.ef p.es (fun x hx=>bound x (List.mem_append.mpr (.inl hx))))
      (zhu_subfunction_entry Z p.gf gf p.gs (bound j (List.mem_append.mpr (.inr (List.mem_cons_self ..)))) ji)
      ik (zhu_subfunction_entry Z p.df df p.ds (bound k (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) kc)
  · intro j i k jt ji ik
    obtain ⟨L,ty,target⟩:=zhu_target_local_support Z ef jt
    obtain ⟨n,bound,⟨p⟩⟩:=choose (L++[j,i]) (by
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact ty x h
      · simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
        rcases h with rfl|rfl
        · exact gf.input_mem_of_pairMember ji
        · exact ff.input_mem_of_pairMember ik)
    exact p.guard.2.2.2.2.1 j i k
      (target n p.e0 p.ef p.es (fun x hx=>bound x (List.mem_append.mpr (.inl hx))))
      (zhu_subfunction_entry Z p.gf gf p.gs (bound j (List.mem_append.mpr (.inr (List.mem_cons_self ..)))) ji)
      (zhu_subfunction_entry Z p.ff ff p.fs (bound i (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) ik)
  · intro i j a b k l c v ia ja ip jq ijk pql kc lv ne
    obtain ⟨L,ty,ai⟩:=zhu_diag_local_support Z df ia
    obtain ⟨H,hy,aj⟩:=zhu_diag_local_support Z df ja
    obtain ⟨n,bound,⟨p⟩⟩:=choose ((L++H)++[i,j,k,l]) (by
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact (List.mem_append.mp h).elim (ty x) (hy x)
      · simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
        rcases h with rfl|rfl|rfl|rfl
        · exact ff.input_mem_of_pairMember ip
        · exact ff.input_mem_of_pairMember jq
        · exact df.input_mem_of_pairMember kc
        · exact ef.input_mem_of_pairMember lv)
    have bd x (hx:x∈[i,j,k,l]):M.mem x n:=bound x (List.mem_append.mpr (.inr hx))
    exact p.guard.2.2.2.2.2.1 i j a b k l c v
      (ai n p.d0 p.df p.ds (fun x hx=>bound x (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hx))))))
      (aj n p.d0 p.df p.ds (fun x hx=>bound x (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hx))))))
      (zhu_subfunction_entry Z p.ff ff p.fs (bd i (by simp)) ip)
      (zhu_subfunction_entry Z p.ff ff p.fs (bd j (by simp)) jq) ijk pql
      (zhu_subfunction_entry Z p.df df p.ds (bd k (by simp)) kc)
      (zhu_subfunction_entry Z p.ef ef p.es (bd l (by simp)) lv) ne
  · intro k c mk kc ne
    obtain ⟨n,bound,⟨p⟩⟩:=choose (List.singleton k) (by
      intro x hx; exact (List.mem_singleton.mp hx).symm▸ef.input_mem_of_pairMember kc)
    exact p.guard.2.2.2.2.2.2.1 k c mk
      (zhu_subfunction_entry Z p.ef ef p.es (bound k (.head _)) kc) ne
  · intro i c v ic iv
    obtain ⟨n,bound,⟨p⟩⟩:=choose (List.singleton i) (by
      intro x hx; exact (List.mem_singleton.mp hx).symm▸rf.input_mem_of_pairMember ic)
    exact p.guard.2.2.2.2.2.2.2 i c v
      (zhu_subfunction_entry Z p.rf rf p.rs (bound i (.head _)) ic)
      (zhu_subfunction_entry Z p.sf sf p.ss (bound i (.head _)) iv)

#print axioms zhu_bad_guard_limit
end UltimateL.RouteCol
